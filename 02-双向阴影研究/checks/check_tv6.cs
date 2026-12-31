// Exact finite checks of (2) and (3) from biased.tex on the six-cube.
// Compile with csc /optimize+ /out:check_tv6.exe check_tv6.cs
// Run check_tv6.exe with an optional positive worker count, default 4.
// Each completed run checks all 7,828,354 labelled increasing indicators.
// All capacities are at most 1,048,576. The proof uses integer arithmetic throughout.
using System;
using System.Collections.Generic;
using System.Diagnostics;
using System.Linq;
using System.Threading.Tasks;

sealed class TvSix {
    const int N=64, n=6, Source=64, Sink=65, Vtx=66, Inf=1048576;
    const int Pairs=192+128;
    readonly int[] head=new int[Vtx], next=new int[Pairs*2],
        dest=new int[Pairs*2], caps=new int[Pairs*2];
    readonly int[] level=new int[Vtx], q=new int[Vtx], ptr=new int[Vtx];
    readonly int[] net=new int[N], tmp=new int[N], beta=new int[n], w=new int[n];
    readonly List<int[]> cuts=new List<int[]>();
    int edges;
    public long Total, Direct, Adjusted, Flows, Spectral;
    public readonly List<ulong> Missing=new List<ulong>();
    static readonly ulong[] Ones = {
        0xaaaaaaaaaaaaaaaaUL,0xccccccccccccccccUL,0xf0f0f0f0f0f0f0f0UL,
        0xff00ff00ff00ff00UL,0xffff0000ffff0000UL,0xffffffff00000000UL };
    static readonly int[][] Steps=MakeSteps();

    static int[][] MakeSteps() {
        var r=new List<int[]>();
        for(int a=0;a<=8;a+=2) for(int b=0;b<=8;b+=2)
        for(int c=0;c<=8;c+=2) for(int d=0;d<=8;d+=2)
            r.Add(new int[]{0,a,b,c,d,0,0});
        return r.OrderBy(v=>v.Sum()).ToArray();
    }

    static int Count(ulong x) {
        x -= (x>>1)&0x5555555555555555UL;
        x = (x&0x3333333333333333UL) + ((x>>2)&0x3333333333333333UL);
        x = (x+(x>>4))&0x0f0f0f0f0f0f0f0fUL;
        return (int)(unchecked(x*0x0101010101010101UL)>>56);
    }

    // Split an upset on the last bit into nested upsets in one less dimension.
    static ulong[] Upsets(int k) {
        if(k==0) return new ulong[]{0,1};
        ulong[] l=Upsets(k-1);
        var ans=new List<ulong>();
        foreach(ulong a in l) foreach(ulong b in l)
            if((a&~b)==0) ans.Add(a|(b<<(1<<(k-1))));
        return ans.ToArray();
    }

    void Arc(int u,int v) {
        next[edges]=head[u]; dest[edges]=v; head[u]=edges++;
        next[edges]=head[v]; dest[edges]=u; head[v]=edges++;
    }
    TvSix() {
        for(int i=0;i<Vtx;i++) head[i]=-1;
        for(int x=0;x<N;x++) {
            Arc(Source,x); Arc(x,Sink);
        }
        for(int x=0;x<N;x++) for(int b=1;b<N;b<<=1)
            if((x&b)==0) Arc(x,x|b);
        if(edges!=Pairs*2) throw new Exception("topology");
    }

    bool Levels() {
        for(int v=0;v<Vtx;v++) level[v]=-1;
        int tail=1;
        q[0]=Source; level[Source]=0;
        for(int k=0;k<tail;k++) {
            int u=q[k];
            for(int e=head[u];e>=0;e=next[e]) {
                int v=dest[e];
                if(caps[e]>0 && level[v]<0) {
                    level[v]=level[u]+1;
                    q[tail++]=v;
                }
            }
        }
        return level[Sink]>=0;
    }

    int Augment(int u,int limit) {
        if(u==Sink) return limit;
        int sent=0;
        for(int e=ptr[u];e>=0;e=next[e]) {
            int v=dest[e];
            if(caps[e]>0 && level[v]==level[u]+1) {
                int z=Augment(v,Math.Min(caps[e],limit-sent));
                caps[e]-=z; caps[e^1]+=z; sent+=z;
                if(sent==limit) return sent;
            }
            ptr[u]=next[e];
        }
        return sent;
    }

    // Return zero on success or a violated upper set otherwise.
    ulong Flow(ulong a,int mass,int scale) {
        Flows++;
        net[0]=scale*mass;
        for(int j=0;j<n;j++) net[0]-=w[j];
        for(int j=0;j<n;j++) {
            int b=1<<j;
            for(int x=0;x<b;x++) net[x|b]=net[x]+2*w[j];
        }
        int need=0, balance=0;
        for(int x=0;x<N;x++) {
            int v=net[x]-scale*N*(int)((a>>x)&1UL);
            net[x]=v; balance+=v;
            int e=4*x;
            caps[e]=Math.Max(v,0); caps[e+1]=0;
            caps[e+2]=Math.Max(-v,0); caps[e+3]=0;
            need+=caps[e];
        }
        if(balance!=0 || need>=Inf) throw new Exception("invalid supply");
        for(int e=4*N;e<edges;e+=2) {caps[e]=Inf; caps[e+1]=0;}
        while(need>0 && Levels()) {
            Array.Copy(head,ptr,Vtx);
            int moved=Augment(Source,need);
            if(moved<=0) throw new Exception("blocking flow");
            need-=moved;
        }
        if(need==0) {
            // Independently recompute divergences from the final upward flow.
            Array.Clear(tmp,0,N);
            for(int e=4*N;e<edges;e+=2) {
                int u=dest[e^1],v=dest[e],f=caps[e^1];
                if(f<0 || (u&v)!=u) throw new Exception("upward edge");
                tmp[u]+=f; tmp[v]-=f;
            }
            for(int x=0;x<N;x++)
                if(tmp[x]!=net[x]) throw new Exception("divergence");
            return 0;
        }
        ulong U=0;
        for(int x=0;x<N;x++) if(level[x]>=0) U|=1UL<<x;
        if(U==0) throw new Exception("empty cut");
        return U;
    }

    void Drops(ulong a) {
        for(int x=0;x<N;x++) tmp[x]=(int)((a>>x)&1UL);
        int len=N;
        // At each step tmp[z] counts accepted strings with suffix z.
        for(int j=0;j<=n;j++) {
            int d=0;
            for(int x=0;x<len/2;x++) d+=Math.Abs(tmp[x]-tmp[len-1-x]);
            if(j>0) beta[j-1]-=d;
            if(j<n) beta[j]=d;
            len/=2;
            for(int x=0;x<len;x++) tmp[x]=tmp[2*x]+tmp[2*x+1];
        }
    }

    // A cut only prunes shifts that fail its necessary linear inequality.
    // No such pruning is used to accept a case. Each accepted indicator
    // has an explicit nonnegative flow with independently checked divergence.
    void AddCut(ulong a,int mass,ulong U) {
        int k=Count(U), val=mass*k-N*Count(a&U);
        int[] cut=new int[n+1];
        cut[0]=val;
        for(int j=0;j<n;j++) {
            cut[j+1]=2*Count(U&Ones[j])-k;
            val+=cut[j+1]*w[j];
        }
        if(val<=0) throw new Exception("cut mismatch");
        cuts.Add(cut);
    }

    // Move s[j+1]/64 from coordinate j to j+1, in sorted order.
    // This can only increase the scalar product with the ordered gammas.
    bool FeasibleShift(int[] s) {
        for(int j=0;j<n;j++) {
            w[j]=beta[j]+s[j]-s[j+1];
            if(w[j]<0) return false;
        }
        foreach(int[] cut in cuts) {
            int val=cut[0];
            for(int j=0;j<n;j++) val+=cut[j+1]*w[j];
            if(val>0) return false;
        }
        return true;
    }

    // Integer Walsh transform. The alternate sign convention changes
    // no square. Give each odd mass to the largest index of its set.
    void Spectrum(ulong a,int mass) {
        int core=0;
        for(int x=0;x<N;x++) {
            tmp[x]=(int)((a>>x)&1UL);
            if(tmp[x]!=0 && ((a>>(N-1-x))&1UL)==0) core++;
        }
        for(int b=1;b<N;b<<=1) for(int j=0;j<N;j+=2*b)
            for(int k=0;k<b;k++) {
                int u=tmp[j+k], v=tmp[j+b+k];
                tmp[j+k]=u+v; tmp[j+b+k]=u-v;
            }
        int sum=0;
        for(int i=0;i<n;i++) {
            int start=1<<i;
            w[i]=0;
            for(int t=start;t<2*start;t++)
                if((Count((ulong)t)&1)!=0) w[i]+=2*tmp[t]*tmp[t];
            sum+=w[i];
        }
        if(sum!=N*core) throw new Exception("spectral mass");
        if(Flow(a,mass,N)!=0) throw new Exception("spectral bound");
        Spectral++;
    }

    void Check(ulong a) {
        Total++;
        int mass=Count(a);
        Spectrum(a,mass);
        Drops(a);
        cuts.Clear();
        foreach(int[] s in Steps) {
            if(!FeasibleShift(s)) continue;
            ulong U=Flow(a,mass,1);
            if(U==0) {
                if(cuts.Count==0) Direct++; else Adjusted++;
                return;
            }
            AddCut(a,mass,U);
        }
        Missing.Add(a);
    }

    public static void Main(string[] args) {
        int workers=args.Length>0 ? int.Parse(args[0]) : 4;
        ulong[] list=Upsets(5);
        if(list.Length!=7581) throw new Exception("enumeration");
        int limit=list.Length;
        if(workers<1) throw new Exception("positive worker count required");
        var clocks=Stopwatch.StartNew();
        var jobs=Enumerable.Range(0,workers).Select(i=>new TvSix()).ToArray();
        Parallel.For(0,workers,i=>{
            TvSix job=jobs[i];
            for(int j=i;j<limit;j+=workers) {
                ulong bottom=list[j];
                foreach(ulong top in list)
                    if((bottom&~top)==0) job.Check(bottom|(top<<32));
            }
        });
        long total=jobs.Sum(j=>j.Total);
        long direct=jobs.Sum(j=>j.Direct), adjusted=jobs.Sum(j=>j.Adjusted);
        long flows=jobs.Sum(j=>j.Flows), spectral=jobs.Sum(j=>j.Spectral);
        ulong[] missing=jobs.SelectMany(j=>j.Missing).OrderBy(x=>x).ToArray();
        Console.WriteLine("slices={0} total={1} direct={2} adjusted={3} missing={4} spectral={5} flows={6} time={7}",
            limit,total,direct,adjusted,missing.Length,spectral,flows,clocks.Elapsed);
        if(missing.Length>0) {
            Console.WriteLine("First missing: {0:x16}",missing[0]);
        }
        if(total!=direct+adjusted+missing.Length) throw new Exception("count");
        if(total!=7828354 || total!=spectral) throw new Exception("Dedekind count");
        if(missing.Length>0) Environment.ExitCode=1;
    }
}

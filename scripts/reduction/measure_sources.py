"""Count files, lines, theorem and definition keywords per module of src/, vendor/ and kernel/generated/,
and their import reachability from RandomizedMetricKMeansStatement.
Usage: measure_sources.py ROOT OUT.json"""
import os,re,sys,json,collections
root=sys.argv[1]
def scan(d,prefix=''):
    mods={}
    for dp,_,fs in os.walk(d):
        for f in fs:
            if f.endswith('.lean'):
                p=os.path.join(dp,f); m=os.path.relpath(p,d)[:-5].replace('/','.')
                mods[m]=p
    return mods
src=scan(os.path.join(root,'src')); ven=scan(os.path.join(root,'vendor')); ker=scan(os.path.join(root,'kernel/generated'))
allm={**src,**ven,**ker}
imp=re.compile(r'^\s*(?:public\s+)?import\s+(.+)$',re.M)
info={}
for m,p in allm.items():
    t=open(p,encoding='utf8').read()
    ims=[]
    for line in imp.findall(t): ims+= line.split()
    nthm=len(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+)*(?:theorem|lemma)\s',t,re.M))
    ndef=len(re.findall(r'^\s*(?:@\[[^\]]*\]\s*)?(?:private\s+|protected\s+|noncomputable\s+|partial\s+|unsafe\s+)*(?:def|abbrev|structure|inductive|instance|class)\b',t,re.M))
    info[m]=dict(lines=t.count('\n'),imports=[i for i in ims if i in allm],thm=nthm,defs=ndef,bytes=len(t))
def closure(starts):
    seen=set();st=list(starts)
    while st:
        x=st.pop()
        if x in seen or x not in info: continue
        seen.add(x); st+=info[x]['imports']
    return seen
finals=['RandomizedMetricKMeansStatement']
C=closure(finals)
def summ(ms):
    return dict(files=len(ms),lines=sum(info[m]['lines'] for m in ms),thm=sum(info[m]['thm'] for m in ms),defs=sum(info[m]['defs'] for m in ms),bytes=sum(info[m]['bytes'] for m in ms))
for name,S in [('src',src),('vendor',ven),('kernel',ker)]:
    ms=set(S); print(name,'all',summ(ms)); print(name,'reached',summ(ms&C)); print(name,'unreached',summ(ms-C))
json.dump(dict(info=info,closure=sorted(C),src=sorted(src),ven=sorted(ven),ker=sorted(ker)),open(sys.argv[2],'w'))

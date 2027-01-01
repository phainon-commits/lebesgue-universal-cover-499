"""Tests of the sample locator. Never changes the source report or patch."""
import argparse, contextlib, copy, hashlib, io, json, os, sys, tempfile
from pathlib import Path
from edge import main as examine, require, translation, rotor, range1
def main():
    args=argparse.ArgumentParser()
    args.add_argument('--base',default='../lower')
    args.add_argument('--patch',default='patch')
    args.add_argument('--trace',default='traces')
    args.add_argument('--report',default='result.json')
    opts=args.parse_args()
    base=Path(opts.base).resolve()
    meta=json.loads((base/opts.report).read_bytes())
    errors=[]
    def reject(title,why,fn):
        try:fn()
        except ValueError as exc:
            require(why in str(exc),(title,why,str(exc)))
            errors.append(title)
            return
        raise ValueError(('unexpected acceptance',title))
    previous=Path.cwd()
    argv=sys.argv
    syspath=list(sys.path)
    with tempfile.TemporaryDirectory(dir=base,prefix='sample-check-') as d:
        folder=Path(d).resolve()
        require(folder.parent==base,'test location')
        def verify(report,patch=opts.patch):
            p=folder/'sample-report.json'
            p.write_text(json.dumps(report),encoding='utf8')
            stream=io.StringIO()
            try:
                sys.argv=['edge.py','--base',str(base),'--trace',opts.trace,'--patch',str(patch),'--report',str(p)]
                with contextlib.redirect_stdout(stream):examine()
            finally:
                sys.argv=argv
                sys.path[:]=syspath
                os.chdir(previous)
            return json.loads(stream.getvalue())
        reject('zero interval','invalid dyadic axis',lambda:range1((2,2,1,1)))
        reject('invalid dyadic index','invalid dyadic axis',lambda:range1((0,32,2,4)))
        reject('angle outside domain','angular range',lambda:rotor((-1,32,0,0),1))
        reject('translation outside range','translation range',lambda:translation((-16,48,0,0),20))
        reject('wrong audit','audit binding',lambda:verify(dict(meta,audit_digest='X')))
        reject('wrong minimum','minimum',lambda:verify(dict(meta,verified_numerator=meta['verified_numerator']-1)))
        reject('wrong denominator','fraction',lambda:verify(dict(meta,twice_den=10**6)))
        i,k,d0=meta['where'];name=f'f{i:02}.jsonl'
        reject('wrong depth','patch depth',lambda:verify(dict(meta,where=[i,k,d0+1])))
        bad=copy.deepcopy(meta)
        bad['inputs']['patches'][name]='X'
        reject('wrong packet digest','patch digest',lambda:verify(bad))
        null=json.dumps([k,None]).encode()+b'\n'
        (folder/name).write_bytes(null)
        bad['inputs']['patches'][name]=hashlib.sha256(null).hexdigest()
        reject('empty packet at matching index','missing patch tree',lambda:verify(bad,folder))
        bad=dict(meta,raw_arg=['unknown'])
        reject('unknown sentinel','raw argument' if meta['retained'] else 'raw sentinel',lambda:verify(bad))
        bad=dict(meta,min_patch=meta['min_patch']+1)
        bad['verified_numerator']=min(bad['min_patch'],bad['raw_min'])
        reject('artificial local minimum','record does not agree',lambda:verify(bad))
        actual=verify(meta)
        require(len(actual['checked'])==2+bool(meta['retained']),'positive control')
    print(json.dumps(dict(rejected=len(errors),cases=errors,positive=len(actual['checked']))))
if __name__=='__main__':main()

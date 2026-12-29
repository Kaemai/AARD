"""Rebuild the sample certificate and grouped calibration from the input."""
import json
from pathlib import Path
from jets import columns, verify, family, check
from check_drives import measured
from field_design import Field, Network, design

def compare(name,data):
    f=Path(name)
    if f.exists(): check(f.read_text()==data,name)
    else: f.write_text(data)

if __name__=='__main__':
    C,labs,t=family(8,4,4,5)
    a=[1]*8
    W=columns(C,labs,t,a,1,5)
    sample={'seed':a}
    check(verify(C,labs,t,8,5,W,1,sample),'affine solve')
    compare('certificate_F5.json',json.dumps(sample,sort_keys=True)+'\n')
    F=Field(9)
    rows=design(8,8,F)
    count,ranks=measured(Network(8,8,F),rows)
    check(count==64 and ranks==[9,64],'grouped F9')
    compare('design_F9_grouped.csv','y1,y2,y3,y4,y5,y6,y7,y8\n'+
            ''.join(','.join(map(str,z))+'\n' for z in rows))
    print('Regenerated F5 certificate and grouped F9 design with both response ranks 9 and 64.')
    print('PASS')

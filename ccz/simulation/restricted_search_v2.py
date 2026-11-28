"""Budget-feasible SPSA with independent finalist remeasurement.
Fresh runs propagate every search and remeasurement query.
"""
from env import *
import numpy as np
import common,restricted as r
def schedule(maximum):
    if maximum<5:return 0,False,0
    if maximum<7:return 1,maximum==6,2
    return min(52,(maximum-5)//2),True,3
def query_limit(scale):
    ix,_=r.search_settings();ledger=r.Ledger(scale);n=0
    while ledger.can(ix,1):ledger.add(ix,1);n+=1
    return n
def search(ins,model,rng,svd=False):
    ix,events=r.search_settings();basis=common.berger_basis(model,6)[0] if svd else common.physical_family_basis(model)
    maximum=query_limit(ins.ledger.scale);pairs,final_mean,final_count=schedule(maximum)
    if maximum<5:return np.zeros(model.dimension),{'action':'budget_stop','evaluations':0,'version':'v2'}
    theta=np.zeros(6);records=[]
    def query(t):
        c=common.clip_correction(basis@t);start=len(ins.records);ins.joint(c,ix,1,sparse=True)
        score=float(np.mean([1-ins.records[start+j]['histogram'][int(event)]/r.CHUNK for j,event in enumerate(events)]))
        records.append((score,c.copy()));return score
    query(theta)
    for k in range(pairs):
        signs=rng.choice([-1.,1.],6);radius=.006/(k+1)**.101
        plus=query(theta+radius*signs);minus=query(theta-radius*signs)
        theta-=.08/(k+1)**.602*(plus-minus)/(2*radius)*signs
        theta=basis.T@common.clip_correction(basis@theta)
    if final_mean:query(theta)
    finalists=[np.zeros(model.dimension)]
    for score,c in sorted(records,key=lambda a:a[0]):
        if all(np.linalg.norm(c-v)>1e-7 for v in finalists):finalists.append(c.copy())
        if len(finalists)==final_count:break
    assert len(finalists)>=2,'a usable budget must compare baseline and candidate'
    scores=[]
    for c in finalists:
        assert ins.ledger.can(ix,1),'independent finalist budget was not reserved'
        scores.append(query(basis.T@c))
    winner=int(np.argmin(scores))
    return finalists[winner],{'action':'deploy' if winner else 'no_update','evaluations':ins.ledger.queries,'search_pairs':pairs,
        'holdout_candidates':len(finalists),'holdout_proxy':scores[winner],'rank':6,'templates':ix,'version':'v2 budget-feasible independent comparison',
        'objective':'same depth2 product-state return; no ideal inverse','maximum_queries':maximum}

// Run with node CheckDegree.mjs. Only integer arithmetic is used.
// Coordinates are A, Re P(i), Im P(i), L*B. L=40! clears all denominators.
const L = Array.from({length:40}, (_,i)=> BigInt(i+1)).reduce((a,b)=>a*b)
const target = [-10416040n,-10416040n,0n,61036687n*L]
const add = (a,b) => a.map((x,i)=> x+b[i])
const dot = (a,b) => a.reduce((s,x,i)=> s+x*b[i],0n)
const det = M => M.length===1 ? M[0][0] : M[0].reduce((s,x,i)=>
  s+(i%2 ? -x:x)*det(M.slice(1).map(r=>r.filter((_,j)=>i!==j))),0n)
function* subsets(n,k,p=[],j=0) {
  if (!k) {yield p; return}
  for (let i=j;i<=n-k;i++) yield* subsets(n,k-1,p.concat(i),i+1)
}
function basis(d) {
  const rows=[]
  let A=1n, E=-L
  const T=[0n,0n]
  for (let n=0;n<=d;n++){
    if(n) { A=1n-BigInt(n)*A; E=-BigInt(n)*E }
    if(n>=2) T.push(4n*L/BigInt(n-1)-T[n-2])
    rows.push([A,[1n,0n,-1n,0n][n%4],[0n,1n,0n,-1n][n%4],E+T[n]])
  }
  // Each forward difference raises the exponent of (1-x) by one.
  for(let h=1;h<=d;h++)
    for(let j=0;j<=d-h;j++) rows[j]=rows[j].map((x,i)=>x-rows[j+1][i])
  return rows
}
function separator(d) {
  const B=basis(d)
  for(const J of subsets(d+1,3)){
    const M=J.map(j=>B[j])
    let v=target.map((_,i)=>(i%2?-1n:1n)*det(M.map(r=>r.filter((_,j)=>i!==j))))
    if(dot(v,target)>0n) v=v.map(x=>-x)
    if(dot(v,target)<0n && B.every(r=>dot(v,r)>=0n)) return J
  }
}
function witness(d) {
  const B=basis(d)
  for(const J of subsets(d+1,4)){
    if(J[0]<13 || J[3]>22) continue
    const M=J.map(j=>B[j]), D=det(M)
    if(!D) continue
    const N=M.map((_,i)=>det(M.map((r,j)=>i===j?target:r)))
    if(N.every(x=>x*D>=0n)){
      const total=M.map((r,i)=>r.map(x=>x*N[i])).reduce(add)
      if(total.some((x,i)=>x!==D*target[i])) throw Error('wrong identity')
      return J
    }
  }
}
// A smallest-support conic representation has independent rows.
function checkSmallSupports(d) {
  const B=basis(d)
  for(let k=1;k<=3;k++) for(const J of subsets(d+1,k)){
    const M=J.map(j=>B[j])
    if(k===3 && det([...M,target])!==0n) continue
    for(const K of subsets(4,k)){
      const rows=M.map(r=>K.map(i=>r[i]))
      const D=det(rows)
      if(!D) continue
      const N=rows.map((_,i)=>det(rows.map((r,j)=>i===j?K.map(l=>target[l]):r)))
      const total=M.map((r,i)=>r.map(x=>x*N[i])).reduce(add)
      if(N.every(x=>x*D>=0n) && total.every((x,i)=>x===D*target[i]))
        throw Error('smaller support: '+J)
      break
    }
  }
  return true
}

const lower=separator(39), upper=witness(40)
if (!lower || !upper) throw Error('missing certificate')
console.log('Separating triple at degree 39:',lower)
console.log('Representing exponents at degree 40:',upper)
console.log('No support of size at most 3 at degree 40:',checkSmallSupports(40))

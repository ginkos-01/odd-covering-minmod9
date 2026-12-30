import MinMod9.FixedPointCore

/-!
# Verified Lean 4 Certificate Checker (`verify_cert`)

Fourth independent zero-float verifier for `certs_r2/*.cert`, directly executing
the exact fixed-point integer primitives from zero-Mathlib `MinMod9.FixedPointCore`
whose rational soundness is formally proved in `MinMod9.FixedPointSoundness`:
- `MinMod9.SCALE_NAT` (`10^12`)
- `MinMod9.SCALE_C3_NAT` (`10^18`)
- `MinMod9.C3_RATIO_NAT` (`10^6`)
- `MinMod9.ceilDivNat` (`ceilDivNat_spec`, `ceilDivNat_div_eq`, `ceilDivNat_iter_eq_pow`)
- `MinMod9.floorDivNat` (`floorDivNat_spec`)
- `MinMod9.mulUpNat` (`mulUpNat_spec`)
- `MinMod9.multLpNat` (`multLpNat_spec`)

Contains zero `Float`, zero `sorry`, zero `admit`, and zero `native_decide`.
This file is an executable target only and is NOT imported by `MinMod9.lean`,
keeping the mathematical proof library completely pure (`IO`-free).
-/

open MinMod9

namespace VerifyCert

structure Branch where
  res : Nat
  wn  : Nat
  gn  : Nat
  gd  : Nat

structure CertData where
  id             : String
  group          : String
  kind           : Nat
  mMin           : Nat
  dropMod        : Nat
  pMax           : Nat
  dtNum          : Nat
  dtDen          : Nat
  d5Num          : Nat
  d5Den          : Nat
  d7Num          : Nat
  d7Den          : Nat
  wTot           : Nat
  branches       : Array Branch
  schedule       : Array (Nat × Nat × Nat)
  cppExactScaled : Nat

def fail {α : Type} (msg : String) : IO α :=
  throw (IO.userError msg)

def require (cond : Bool) (msg : String) : IO Unit :=
  if cond then pure () else fail msg

def tokenize (s : String) : Array String :=
  (s.splitOn "\n").foldl (init := #[]) fun acc line =>
    (line.splitOn "\r").foldl (init := acc) fun acc2 l2 =>
      (l2.splitOn " ").foldl (init := acc2) fun acc3 tok =>
        (tok.splitOn "\t").foldl (init := acc3) fun acc4 t =>
          if t.isEmpty then acc4 else acc4.push t

def parseNatTok (toks : Array String) (idx : Nat) (label : String) : IO Nat := do
  let some t := toks[idx]? | fail s!"Unexpected EOF parsing {label}"
  let some n := t.toNat? | fail s!"Invalid Nat '{t}' for {label}"
  pure n

def parseStrTok (toks : Array String) (idx : Nat) (label : String) : IO String := do
  let some t := toks[idx]? | fail s!"Unexpected EOF parsing {label}"
  pure t

def parseCert (path : System.FilePath) : IO CertData := do
  let content ← IO.FS.readFile path
  let toks := tokenize content
  let mut i : Nat := 0
  let mut id := ""
  let mut grp := ""
  let mut kind := 0
  let mut mMin := 0
  let mut dropMod := 0
  let mut pMax := 0
  let mut dtNum := 0
  let mut dtDen := 0
  let mut d5Num := 0
  let mut d5Den := 0
  let mut d7Num := 0
  let mut d7Den := 0
  let mut wTot := 0
  let mut branches : Array Branch := #[]
  let mut schedule : Array (Nat × Nat × Nat) := #[]
  let mut cppExact := 0
  while i < toks.size do
    let key ← parseStrTok toks i "key"
    i := i + 1
    if key == "id" then
      id ← parseStrTok toks i "id"; i := i + 1
    else if key == "group" then
      grp ← parseStrTok toks i "group"; i := i + 1
    else if key == "kind" then
      kind ← parseNatTok toks i "kind"; i := i + 1
    else if key == "m_min" then
      mMin ← parseNatTok toks i "m_min"; i := i + 1
    else if key == "drop_mod" then
      dropMod ← parseNatTok toks i "drop_mod"; i := i + 1
    else if key == "p_max" then
      pMax ← parseNatTok toks i "p_max"; i := i + 1
    else if key == "W_tot" then
      wTot ← parseNatTok toks i "W_tot"; i := i + 1
    else if key == "cpp_exact_scaled" then
      cppExact ← parseNatTok toks i "cpp_exact_scaled"; i := i + 1
    else if key == "dt" then
      dtNum ← parseNatTok toks i "dt_num"; dtDen ← parseNatTok toks (i + 1) "dt_den"; i := i + 2
    else if key == "d5" then
      d5Num ← parseNatTok toks i "d5_num"; d5Den ← parseNatTok toks (i + 1) "d5_den"; i := i + 2
    else if key == "d7" then
      d7Num ← parseNatTok toks i "d7_num"; d7Den ← parseNatTok toks (i + 1) "d7_den"; i := i + 2
    else if key == "branches" then
      let k ← parseNatTok toks i "branches_count"; i := i + 1
      let mut arr := Array.mkEmpty k
      for _ in [0:k] do
        let r  ← parseNatTok toks i "br_res"
        let wn ← parseNatTok toks (i + 1) "br_wn"
        let gn ← parseNatTok toks (i + 2) "br_gn"
        let gd ← parseNatTok toks (i + 3) "br_gd"
        arr := arr.push ⟨r, wn, gn, gd⟩
        i := i + 4
      branches := arr
    else if key == "schedule" then
      let k ← parseNatTok toks i "schedule_count"; i := i + 1
      let mut arr := Array.mkEmpty k
      for _ in [0:k] do
        let p  ← parseNatTok toks i "sched_p"
        let kn ← parseNatTok toks (i + 1) "sched_kn"
        let kd ← parseNatTok toks (i + 2) "sched_kd"
        arr := arr.push (p, kn, kd)
        i := i + 3
      schedule := arr
    else
      fail s!"Unknown key '{key}' in {path}"
  pure ⟨id, grp, kind, mMin, dropMod, pMax, dtNum, dtDen, d5Num, d5Den, d7Num, d7Den,
        wTot, branches, schedule, cppExact⟩

def sievePrimes (limit : Nat) : Array Nat := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (limit + 1)
  for _ in [0:limit + 1] do
    bs := bs.push 1
  if limit >= 0 then bs := bs.set! 0 0
  if limit >= 1 then bs := bs.set! 1 0
  let mut i : Nat := 2
  while i * i <= limit do
    if bs.get! i == 1 then
      let mut j := i * i
      while j <= limit do
        bs := bs.set! j 0
        j := j + i
    i := i + 1
  let mut primes : Array Nat := Array.mkEmpty 700000
  for n in [2:limit + 1] do
    if bs.get! n == 1 then
      primes := primes.push n
  return primes

def makeGrid : Array Nat := Id.run do
  let mut gx : Array Nat := Array.mkEmpty 900
  for h in [1:513] do
    gx := gx.push h
  let mut cur : Nat := 513
  while cur < 10000000 do
    gx := gx.push cur
    cur := (cur * 103 + 99) / 100
  gx := gx.push cur
  return gx

def bisectLeft (gx : Array Nat) (h : Nat) : Nat := Id.run do
  let mut lo : Nat := 0
  let mut hi : Nat := gx.size
  while lo < hi do
    let mid := (lo + hi) / 2
    if gx[mid]! < h then lo := mid + 1 else hi := mid
  return lo

def evalVUp (gx : Array Nat) (V : Array Nat) (C3 : Nat) (xmax : Nat) (h : Nat) : Nat :=
  if h >= xmax then
    ceilDivNat (C3 * (h * h * h)) C3_RATIO_NAT
  else
    let idx := bisectLeft gx h
    let x1 := gx[idx]!
    if x1 == h then
      V[idx]!
    else
      let x0 := gx[idx - 1]!
      let v0 := V[idx - 1]!
      let v1 := V[idx]!
      v0 + ceilDivNat ((v1 - v0) * (h - x0)) (x1 - x0)

def tailCoeffC3 (primes10m : Array Nat) (pMax dtNum dtDen : Nat) : IO Nat := do
  let N := primes10m.size
  let pLast := primes10m[N - 1]!
  require (pLast > 13 * N) s!"Rosser check failed: {pLast} <= {13 * N}"
  let cNum := dtDen
  let cDen := dtDen - dtNum
  let factor := ceilDivNat (cNum * 4 * dtDen * dtDen * SCALE_C3_NAT) (cDen * 27 * dtNum * dtNum)
  require (14 * (pLast - 1) * (pLast - 1) * cDen >= cNum * (7 * pLast * pLast - 2 * pLast + 1))
    s!"Tail growth inequality failed at p_last={pLast}"
  let mut e3 := SCALE_C3_NAT
  let mut sumRaw : Nat := 0
  for p in primes10m do
    if p > pMax then
      let pm1 := p - 1
      let pm13 := pm1 * pm1 * pm1
      sumRaw := sumRaw + ceilDivNat (factor * e3) pm13
      let poly := 7 * p * p - 2 * p + 1
      e3 := e3 + ceilDivNat (e3 * cNum * poly) (cDen * pm13)
  let s := ceilDivNat sumRaw SCALE_C3_NAT
  let rem := ceilDivNat (factor * e3) (SCALE_C3_NAT * 1440 * N * N)
  pure (s + rem)

def geomM3 (q gn gd : Nat) : Nat :=
  let qm1 := q - 1
  SCALE_NAT + ceilDivNat (gn * (7 * q * q - 2 * q + 1) * SCALE_NAT) (gd * qm1 * qm1 * qm1)

def geomTailM3 (q gn gd md : Nat) : IO Nat := do
  let qm1 := q - 1
  let d1 := md + 1
  require (2 * (d1 * d1 * d1 + 3 * d1 * d1 + 3 * d1 + 1) <= q * d1 * d1 * d1)
    s!"Geom tail ratio failed for q={q}, md={md}"
  pure (ceilDivNat (2 * gn * qm1 * (d1 * d1 * d1) * SCALE_NAT) (gd * (q ^ (md + 1))))

def posSub (a b : Nat) : Nat := a - b

def isExcludedPrime (kind drop p : Nat) : Bool :=
  (kind == 0 && drop == 111317 && (p == 11 || p == 13 || p == 17)) ||
  (kind == 0 && drop == 111319 && (p == 11 || p == 13 || p == 19)) ||
  (kind == 0 && drop == 111323 && (p == 11 || p == 13 || p == 23)) ||
  (kind == 0 && (drop == 111325 || drop == 111345) && (p == 11 || p == 13)) ||
  (kind == 2 && drop == 2111 && p == 11) ||
  (kind == 2 && drop == 2113 && p == 13) ||
  (kind == 3 && drop == 211719 && (p == 17 || p == 19)) ||
  (kind == 3 && (drop == 211763 || drop == 211749) && p == 17) ||
  (kind == 3 && (drop == 211949 || drop == 211963) && p == 19) ||
  (kind == 3 && drop == 211723 && (p == 17 || p == 23)) ||
  (kind == 3 && drop == 211923 && (p == 19 || p == 23)) ||
  (kind == 3 && (drop == 111335 || drop == 111363) && (p == 11 || p == 13)) ||
  (kind == 4 && drop == 111327 && (p == 11 || p == 13)) ||
  (kind == 4 && drop == 2711 && p == 11)

def isDrop49 (kind drop : Nat) : Bool :=
  kind == 3 && (drop == 214963 || drop == 211749 || drop == 211949)

def insertAccum (arr : Array (Nat × Nat)) (h v : Nat) : Array (Nat × Nat) :=
  Id.run do
    for idx in [0:arr.size] do
      let (hk, vk) := arr[idx]!
      if hk == h then
        return arr.set! idx (hk, vk + v)
    return arr.push (h, v)

def buildInit (cert : CertData) : IO (Nat × Nat × Array (Nat × Nat) × Nat) := do
  let kind := cert.kind
  let mMin := cert.mMin
  let drop := cert.dropMod
  let d5n := cert.d5Num
  let d5d := cert.d5Den
  let d7n := cert.d7Num
  let d7d := cert.d7Den
  let g5n := d5d
  let g5d := d5d - d5n
  let m5 := 10
  let m3 := 16
  let mut p5 : Array Nat := Array.replicate (m5 + 1) 0
  p5 := p5.set! 1 (ceilDivNat ((5 * g5d - g5n) * SCALE_NAT) (5 * g5d))
  for d in [2:m5 + 1] do
    p5 := p5.set! d (ceilDivNat (4 * g5n * SCALE_NAT) (g5d * (5 ^ d)))
  let m3_5 := geomM3 5 g5n g5d
  let tm3_5 ← geomTailM3 5 g5n g5d m5

  let mut p3 : Array Nat := Array.replicate (m3 + 1) 0
  let mut m3_3 : Nat := 0
  let mut tm3_3 : Nat := 0
  let mut L5 : Nat := 0
  let mut L7 : Nat := 0

  if kind == 0 || kind == 2 || kind == 3 then
    p3 := p3.set! 1 (ceilDivNat (9 * SCALE_NAT) 15)
    for d in [2:m3 + 1] do
      p3 := p3.set! d (ceilDivNat (12 * SCALE_NAT) (5 * (3 ^ d)))
    m3_3 := geomM3 3 6 5
    tm3_3 ← geomTailM3 3 6 5 m3
    if kind == 0 then
      if mMin == 9 && drop == 15 then
        L5 := ceilDivNat (7 * SCALE_NAT) 95
      else if mMin == 9 && (drop == 0 || drop == 111317 || drop == 111319 || drop == 111323) then
        L5 := ceilDivNat (3 * SCALE_NAT) 19
      else if mMin == 9 && drop == 111325 then
        L5 := ceilDivNat (5 * SCALE_NAT) 33
      else if mMin == 9 && drop == 111345 then
        L5 := ceilDivNat (37 * SCALE_NAT) 285
      else if mMin == 7 && drop == 15 then
        L5 := ceilDivNat (3 * SCALE_NAT) 10
      else
        fail s!"Unknown kind=0 spec ({mMin}, {drop})"
      L7 := 0
    else if kind == 2 then
      if drop == 2135 then
        L5 := ceilDivNat (3 * SCALE_NAT) 19
        L7 := ceilDivNat (293 * SCALE_NAT) 3800
      else if drop == 2111 || drop == 2113 then
        L5 := ceilDivNat (3 * SCALE_NAT) 19
        L7 := ceilDivNat (413 * SCALE_NAT) 3800
      else if drop == 2145 then
        L5 := ceilDivNat (37 * SCALE_NAT) 285
        L7 := ceilDivNat (413 * SCALE_NAT) 3800
      else if drop == 2125 then
        L5 := ceilDivNat (5 * SCALE_NAT) 33
        L7 := ceilDivNat (2093 * SCALE_NAT) 19800
      else
        fail s!"Unknown kind=2 drop={drop}"
    else
      L5 := ceilDivNat (3 * SCALE_NAT) 19
      let drop21 := drop != 111335 && drop != 111363
      let drop35 := drop == 111335
      let drop49 := drop == 214963 || drop == 211749 || drop == 211949
      let drop63 := drop == 214963 || drop == 211763 || drop == 111363 || drop == 211963
      let c7n := d7d
      let c7d := d7d - d7n
      let pp294 := fun (s : Nat) => posSub (s * d7d) (294 * d7n)
      let t5max := 10
      let mut acc : Nat := 0
      for t5 in [0:t5max + 1] do
        let (pn, pd_) :=
          if t5 == 0 then (5 * g5d - g5n, 5 * g5d)
          else (4 * g5n, g5d * (5 ^ (t5 + 1)))
        let b0 := (if drop49 then 1 else 7) +
          (if t5 == 0 then 0 else (if drop35 then 7 else 49) + 49 * (t5 - 1))
        let c0 := (if drop21 then 7 else 49) + 49 * t5
        let c9 := (if drop63 then 7 else 49) + 49 * t5
        let ck := 49 * (t5 + 1)
        let x0 := pp294 b0
        if x0 > 0 then
          acc := acc + ceilDivNat (x0 * pn * SCALE_NAT) (294 * d7d * pd_)
        let x1 := pp294 (b0 + c0) - pp294 b0
        if x1 > 0 then
          acc := acc + ceilDivNat (2 * x1 * pn * SCALE_NAT) (5 * 294 * d7d * pd_)
        let x2 := pp294 (b0 + c0 + c9) - pp294 (b0 + c0)
        if x2 > 0 then
          acc := acc + ceilDivNat (2 * x2 * pn * SCALE_NAT) (15 * 294 * d7d * pd_)
        for j in [1:15] do
          let sHi := b0 + c0 + c9 + j * ck
          let xj := pp294 sHi - pp294 (sHi - ck)
          if xj > 0 then
            acc := acc + ceilDivNat (2 * xj * pn * SCALE_NAT) (5 * (3 ^ (j + 1)) * 294 * d7d * pd_)
        acc := acc + ceilDivNat ((t5 + 1) * pn * SCALE_NAT) (30 * (3 ^ 15) * pd_)
      let pt5Tn := g5n
      let pt5Td := g5d * (5 ^ (t5max + 1))
      acc := acc + ceilDivNat (4 * pt5Tn * SCALE_NAT) pt5Td
      L7 := ceilDivNat (c7n * acc) c7d
  else
    require (kind == 1 || kind == 4) s!"Unsupported kind={kind}"
    let W := cert.wTot
    let brs := cert.branches
    let wSum := brs.foldl (fun s b => s + b.wn) 0
    require (wSum == W) s!"Branch weights != W in {cert.id}"
    let mut maxW1 : Nat := 0
    for a1 in [0:3] do
      let s := brs.foldl (fun acc b => if b.res % 3 == a1 then acc + b.wn else acc) 0
      if s > maxW1 then maxW1 := s
    let mut maxW2 : Nat := 0
    let mut maxWg : Nat := 0
    let mut mwgN : Nat := 0
    let mut mwgD : Nat := 1
    for b in brs do
      if b.wn > maxW2 then maxW2 := b.wn
      let wg := ceilDivNat (b.wn * b.gn * SCALE_NAT) (W * b.gd)
      if wg > maxWg then maxWg := wg
      if b.wn * b.gn * mwgD > mwgN * W * b.gd then
        mwgN := b.wn * b.gn
        mwgD := W * b.gd
    let p1s := ceilDivNat (maxW1 * SCALE_NAT) W
    let p2s := ceilDivNat (maxW2 * SCALE_NAT) W
    let p1lo := floorDivNat (maxW1 * SCALE_NAT) W
    let p2lo := floorDivNat (maxW2 * SCALE_NAT) W
    p3 := p3.set! 1 (SCALE_NAT - p1lo)
    p3 := p3.set! 2 (p1s - p2lo)
    p3 := p3.set! 3 (p2s - floorDivNat (mwgN * SCALE_NAT) (3 * mwgD))
    for k in [4:m3 + 1] do
      p3 := p3.set! k (ceilDivNat (2 * mwgN * SCALE_NAT) (mwgD * (3 ^ (k - 2))))
    m3_3 := SCALE_NAT + 7 * p1s + 19 * p2s + ceilDivNat (59 * mwgN * SCALE_NAT) (4 * mwgD)
    tm3_3 := ceilDivNat (4 * mwgN * ((m3 + 1) ^ 3) * SCALE_NAT) (mwgD * (3 ^ (m3 - 1)))

    -- Partition-free convex-order L5 (supports standard, 2745, and 2725)
    let c5n := d5d
    let c5d := d5d - d5n
    let isD45 := drop == 2745
    let isD25 := drop == 2725
    let den5 := if isD25 then 100 else 20
    let step5 := if isD25 then 25 else 5
    let d9Term := if isD45 then 1 else step5
    let pp5 := fun (s : Nat) => posSub (s * d5d) (den5 * d5n)
    let mut bestL5 : Nat := 0
    for a1 in [0:3] do
      for a2 in [1:9] do
        let mut acc : Nat := 0
        for b in brs do
          let s := 1 + (if b.res % 3 == a1 then step5 else 0) + (if b.res == a2 then d9Term else 0)
          let x := pp5 s
          if x > 0 then
            acc := acc + ceilDivNat (b.wn * x * SCALE_NAT) (W * den5 * d5d)
        for t in [1:17] do
          let mut bt : Nat := 0
          for b in brs do
            let s := 1 + (if b.res % 3 == a1 then step5 else 0) + (if b.res == a2 then d9Term else 0)
            let diff := pp5 (s + step5 * t) - pp5 (s + step5 * (t - 1))
            if diff > 0 then
              let v := ceilDivNat (b.wn * b.gn * diff * SCALE_NAT) (W * b.gd * den5 * d5d)
              if v > bt then bt := v
          if bt > 0 then
            acc := acc + ceilDivNat bt (3 ^ t)
        acc := acc + ceilDivNat maxWg (8 * (3 ^ 16))
        let v := ceilDivNat (c5n * acc) c5d
        if v > bestL5 then bestL5 := v
    L5 := bestL5

    if kind == 1 then
      let c7n := d7d
      let c7d := d7d - d7n
      let pp42 := fun (s : Nat) => posSub (s * d7d) (42 * d7n)
      let t5max := 14
      let t3max := 16
      let pt5Tn := g5n
      let pt5Td := g5d * (5 ^ (t5max + 1))
      let mut bestL7 : Nat := 0
      for a1 in [0:3] do
        for a2 in [1:9] do
          let mut m1v : Nat := 0
          for b in brs do
            let c1 := 1 + (if b.res % 3 == a1 then 1 else 0) + (if b.res == a2 then 1 else 0)
            m1v := m1v + ceilDivNat (b.wn * c1 * SCALE_NAT) W
          m1v := m1v + ceilDivNat maxWg 2
          let mut acc : Nat := 0
          for t5 in [0:t5max + 1] do
            let (pn, pd_) :=
              if t5 == 0 then (5 * g5d - g5n, 5 * g5d)
              else (4 * g5n, g5d * (5 ^ (t5 + 1)))
            let mult := 7 * (t5 + 1)
            for b in brs do
              let s42 := 1 + 7 * t5 + (if b.res % 3 == a1 then 1 + 7 * t5 else 0) +
                (if b.res == a2 then mult else 0)
              let x := pp42 s42
              if x > 0 then
                acc := acc + ceilDivNat (b.wn * pn * x * SCALE_NAT) (W * pd_ * 42 * d7d)
            for t in [1:t3max + 1] do
              let mut bt : Nat := 0
              for b in brs do
                let s42 := 1 + 7 * t5 + (if b.res % 3 == a1 then 1 + 7 * t5 else 0) +
                  (if b.res == a2 then mult else 0)
                let diff := pp42 (s42 + mult * t) - pp42 (s42 + mult * (t - 1))
                if diff > 0 then
                  let v := ceilDivNat (b.wn * b.gn * diff * SCALE_NAT) (W * b.gd * 42 * d7d)
                  if v > bt then bt := v
              if bt > 0 then
                acc := acc + ceilDivNat (bt * pn) ((3 ^ t) * pd_)
            acc := acc + ceilDivNat (maxWg * (t5 + 1) * pn) (12 * (3 ^ t3max) * pd_)
          acc := acc + ceilDivNat (3 * m1v * pt5Tn) pt5Td
          let v := ceilDivNat (c7n * acc) c7d
          if v > bestL7 then bestL7 := v
      L7 := bestL7
    else
      L7 := 0

  let mut initP : Array (Nat × Nat) := #[]
  for d3 in [1:m3 + 1] do
    for d5 in [1:m5 + 1] do
      initP := insertAccum initP (d3 * d5) (mulUpNat p3[d3]! p5[d5]!)
  let initTailM3 := mulUpNat tm3_3 m3_5 + mulUpNat m3_3 tm3_5
  pure (L5, L7, initP, initTailM3)

def buildHeLookup (gx : Array Nat) : Array (Array (Nat × Nat × Nat × Nat × Nat)) := Id.run do
  let xmax := gx[gx.size - 1]!
  let mut outer := Array.mkEmpty gx.size
  for h in gx do
    let mut row := Array.mkEmpty 10
    for e in [1:11] do
      let he := h * (e + 1)
      if he >= xmax then
        row := row.push (e + 1, 2, he * he * he, 0, 0)
      else
        let idx := bisectLeft gx he
        if gx[idx]! == he then
          row := row.push (e + 1, 0, idx, 0, 0)
        else
          let x0 := gx[idx - 1]!
          let x1 := gx[idx]!
          row := row.push (e + 1, 1, idx - 1, he - x0, x1 - x0)
    outer := outer.push row
  return outer

def fmtDec (x : Nat) (dp : Nat) : String :=
  let whole := x / SCALE_NAT
  let frac := toString (x % SCALE_NAT)
  let pad := String.ofList (List.replicate (12 - frac.length) '0')
  let fs := (pad ++ frac).take dp
  s!"{whole}.{fs}"

def verifyOne (path : System.FilePath) (primes10m : Array Nat) (gx : Array Nat)
    (heLookup : Array (Array (Nat × Nat × Nat × Nat × Nat))) (h3 : Array Nat)
    (tcCache : Array ((Nat × Nat × Nat) × Nat)) :
    IO (String × Array ((Nat × Nat × Nat) × Nat)) := do
  let cert ← parseCert path
  let key := (cert.pMax, cert.dtNum, cert.dtDen)
  let mut cache := tcCache
  let mut c3Init : Nat := 0
  let mut foundTc := false
  for (k, v) in cache do
    if k == key then c3Init := v; foundTc := true
  if !foundTc then
    c3Init ← tailCoeffC3 primes10m cert.pMax cert.dtNum cert.dtDen
    cache := cache.push (key, c3Init)

  -- Check schedule primes match [7, p_max] exactly
  let mut expIdx : Nat := 0
  for p in primes10m do
    if 7 <= p && p <= cert.pMax then
      require (expIdx < cert.schedule.size) s!"Schedule too short in {cert.id}"
      let (sp, kn, kd) := cert.schedule[expIdx]!
      require (sp == p && 0 < kn && kn < kd) s!"Bad (p,kn,kd)=({sp},{kn},{kd}) in {cert.id}"
      expIdx := expIdx + 1
  require (expIdx == cert.schedule.size) s!"Schedule too long in {cert.id}"

  let B := gx.size
  let xmax := gx[B - 1]!
  let xmax2 := xmax * xmax
  let xmax3 := xmax2 * xmax
  let dxLast := xmax - gx[B - 2]!
  let (L5, L7, initP, initTailM3) ← buildInit cert

  let mut C3 := c3Init
  let mut V : Array Nat := Array.mkEmpty B
  for b in [0:B] do
    V := V.push (ceilDivNat (C3 * h3[b]!) C3_RATIO_NAT)

  let k42_41 := ceilDivNat (42 * SCALE_NAT) 41
  let k294_293 := ceilDivNat (294 * SCALE_NAT) 293
  let mut multL7 := SCALE_NAT
  let mut Vn : Array Nat := Array.replicate B 0
  let mut Vnew : Array Nat := Array.replicate B 0

  let nSched := cert.schedule.size
  for revIdx in [0:nSched] do
    let (p, kn, kd) := cert.schedule[nSched - 1 - revIdx]!
    let qm1 := p - 1
    let cn := kd
    let cd := kd - kn
    let (gcn, gcd) := if p * cd < cn then (p, 1) else (cn, cd)
    let gcUp := ceilDivNat (gcn * SCALE_NAT) gcd
    let thetaCap := floorDivNat (gcd * SCALE_NAT) gcn
    let multLp := multLpNat V[0]!
    if p == 7 then multL7 := multLp
    let pIsDrop := isExcludedPrime cert.kind cert.dropMod p
    let pIs7Ext := p == 7 && (cert.kind == 1 || cert.kind == 2 || cert.kind == 3)
    let pIs7K0 := p == 7 && (cert.kind == 0 || cert.kind == 4)
    let kap7_1 := if isDrop49 cert.kind cert.dropMod then k294_293 else k42_41
    let mut ppows : Array Nat := Array.mkEmpty 12
    let mut pp := 1
    for _ in [0:12] do
      ppows := ppows.push pp
      pp := pp * p

    let c3nBase := C3 +
      ceilDivNat (C3 * gcn * (7 * p * p - 2 * p + 1)) (gcd * qm1 * qm1 * qm1) +
      ceilDivNat (cn * multLp * C3_RATIO_NAT) (cd * qm1 * xmax2)

    for b in [0:B] do
      let h := gx[b]!
      let mut lpUp : Nat := 0
      let mut kapUp : Nat := gcUp
      if pIs7Ext then
        if h == 1 && kap7_1 < kapUp then kapUp := kap7_1
      else if pIs7K0 || pIsDrop then
        let an := posSub (p * h) qm1
        let ad := p * qm1
        if an * kd > kn * ad then
          lpUp := ceilDivNat (cn * (an * kd - kn * ad) * SCALE_NAT) (cd * ad * kd)
        else if an * kd < kn * ad && an < ad then
          let ka := ceilDivNat (ad * SCALE_NAT) (ad - an)
          if ka < kapUp then kapUp := ka
      else
        if h * kd > kn * qm1 then
          lpUp := ceilDivNat (cn * (h * kd - kn * qm1) * SCALE_NAT) (cd * qm1 * kd)
        else if h * kd < kn * qm1 && h < qm1 then
          let ka := ceilDivNat (qm1 * SCALE_NAT) (qm1 - h)
          if ka < kapUp then kapUp := ka

      let vh := V[b]!
      let mut dv : Nat := 0
      let row := heLookup[b]!
      for (e1, mode, i0, numDx, denDx) in row do
        let vhe :=
          if mode == 0 then V[i0]!
          else if mode == 1 then
            let vi := V[i0]!
            vi + ceilDivNat ((V[i0 + 1]! - vi) * numDx) denDx
          else
            ceilDivNat (C3 * i0) C3_RATIO_NAT
        if vhe > vh then
          dv := dv + ceilDivNat (qm1 * (vhe - vh)) ppows[e1]!
      dv := dv + ceilDivNat (ceilDivNat (C3 * h3[b]! * 2197) C3_RATIO_NAT) ppows[11]!
      let th := if dv < thetaCap then dv else thetaCap
      let step := mulUpNat lpUp multLp + vh +
        ceilDivNat (th * kapUp + (dv - th) * gcUp) SCALE_NAT
      Vn := Vn.set! b step

    let v0 := Vn[0]!
    Vnew := Vnew.set! 0 v0
    Vnew := Vnew.set! 1 (if Vn[1]! >= v0 then Vn[1]! else v0)
    for b in [2:B] do
      let dxPrev := gx[b - 1]! - gx[b - 2]!
      let dxCur := gx[b]! - gx[b - 1]!
      let v1 := Vnew[b - 1]!
      let dvPrev := v1 - Vnew[b - 2]!
      let minV := v1 + ceilDivNat (dvPrev * dxCur) dxPrev
      let vb := if Vn[b]! >= minV then Vn[b]! else minV
      require (vb >= v1) s!"Monotonicity fail in {cert.id} p={p} b={b}"
      require ((vb - v1) * dxPrev >= dvPrev * dxCur) s!"Convexity fail in {cert.id} p={p} b={b}"
      Vnew := Vnew.set! b vb
    let tmp := V
    V := Vnew
    Vnew := tmp

    let req1 := ceilDivNat (V[B - 1]! * C3_RATIO_NAT) xmax3
    let req2 := ceilDivNat ((V[B - 1]! - V[B - 2]!) * C3_RATIO_NAT) (3 * xmax2 * dxLast)
    C3 := max c3nBase (max req1 req2)

  let mut c3Glob := C3
  for b in [0:B] do
    let req := ceilDivNat (V[b]! * C3_RATIO_NAT) h3[b]!
    if req > c3Glob then c3Glob := req

  let mut initExp : Nat := 0
  for (h, pr) in initP do
    initExp := initExp + mulUpNat pr (evalVUp gx V C3 xmax h)
  initExp := initExp + ceilDivNat (initTailM3 * c3Glob) SCALE_C3_NAT

  let multL5 := multLpNat V[0]!
  let tot := mulUpNat L5 multL5 + mulUpNat L7 multL7 + initExp
  require (tot == cert.cppExactScaled) s!"MISMATCH in {cert.id}: LEAN={tot} != CPP={cert.cppExactScaled}"

  let status ←
    if cert.group == "T1" || cert.group == "T2" then
      require (tot < SCALE_NAT) s!"Expected < 1 for {cert.id}, got {tot}"
      pure "PASS (<1)"
    else if cert.group == "NC" then
      require (tot > SCALE_NAT) s!"Expected > 1 for {cert.id}, got {tot}"
      pure "OK (>1)"
    else
      pure "RECORD"

  let line := s!"  [{cert.id}] L5={fmtDec L5 4} L7={fmtDec L7 4} E0={fmtDec initExp 4} | LEAN={fmtDec tot 6} CPP={fmtDec cert.cppExactScaled 6} (EXACT, diff=0)  {status}"
  pure (line, cache)

end VerifyCert

open VerifyCert in
def main (args : List String) : IO Unit := do
  let mut cdir : String := ""
  let mut wanted : List String := []
  let mut rem := args
  while !rem.isEmpty do
    match rem with
    | "--cert-dir" :: d :: rest =>
      cdir := d; rem := rest
    | a :: rest =>
      if a.startsWith "--cert-dir=" then
        cdir := (a.drop 11).toString
      else if a == "--help" || a == "-h" then
        IO.println "Usage: verify_cert [--cert-dir DIR] [CERT_ID ...]"
        return ()
      else
        wanted := wanted ++ [a]
      rem := rest
    | [] => rem := []
  if cdir.isEmpty then
    cdir := "certs_r2"
    if !(← System.FilePath.pathExists cdir) then
      cdir := "../release_minmod9/certs_r2"

  let entries ← (System.FilePath.mk cdir).readDir
  let mut paths : Array System.FilePath := #[]
  for e in entries do
    if e.fileName.endsWith ".cert" then
      let stem := String.ofList (e.fileName.toList.take (e.fileName.length - 5))
      if wanted.isEmpty || wanted.contains stem then
        paths := paths.push e.path
  paths := paths.qsort (fun a b => a.toString < b.toString)
  require (!paths.isEmpty) s!"No matching .cert files in {cdir}"

  let t0 ← IO.monoMsNow
  let primes10m := sievePrimes 10000000
  let gx := makeGrid
  let heLookup := buildHeLookup gx
  let h3 := gx.map (fun h => h * h * h)
  let t1 ← IO.monoMsNow
  IO.println s!"Lean 4 verify_cert: sieved {primes10m.size} primes <= 10^7, grid B={gx.size}, xmax={gx[gx.size - 1]!}, certs={paths.size} ({t1 - t0} ms)"

  let mut cache : Array ((Nat × Nat × Nat) × Nat) := #[]
  for p in paths do
    let (line, cache') ← verifyOne p primes10m gx heLookup h3 cache
    cache := cache'
    IO.println line
    (← IO.getStdout).flush

  let t2 ← IO.monoMsNow
  IO.println s!"\nLEAN VERIFIER PASSED ({paths.size}/{paths.size} certs, EXACT diff=0, elapsed {t2 - t0} ms)"

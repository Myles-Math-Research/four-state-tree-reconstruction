import FiveLift
namespace Coins.Vert

/-! Bits 0 and 1 ask U. Bits 2 through 4 ask V. The low five bits of
a vertex mark terminal redraws. The next two bits mark internal redraws
under masks 5 and 10, 7 or 13, respectively. Scores are integers.
Both witness tables below are checked, not trusted. -/
def odd (s : ℕ) := ((0x96696996 : ℕ) >>> s) &&& 1 == 1
def allowed (split : Bool) (s e : ℕ) : Bool :=
  if split then !(odd (s &&& e &&& 3)) && !(odd (s &&& e &&& 28)) else !(odd (s &&& e))

def live (split : Bool) (v s : ℕ) : Bool :=
  let z := v / 128
  let e := if z = 0 then 10 else if z = 1 then 7 else 13
  s &&& v &&& 31 == 0 && (v &&& 32 == 0 || allowed split s 5) &&
    (v &&& 64 == 0 || allowed split s e)

def masks (v : ℕ) := [5,6,9,10,17,18,29,30].filter (live true v)
def form (v : ℕ) : List ℤ :=
  let terms := masks v
  [0,2,8,10,16,18,24,26].map fun w =>
    (terms.map fun m => if odd (m &&& w) then (-1:ℤ) else 1).sum

def survives (v s : ℕ) : ℤ := if live false v s then 1 else 0

def pairs (v : ℕ) : List ℤ :=
  let d := survives v
  let singles := d 1 + d 2 + d 4 + d 8 + d 16
  let triples := d 7 + d 11 + d 13 + d 14 + d 19 + d 21 + d 22 + d 25 + d 26 + d 28
  let a := 4*(d 1 + d 2 + d 16 - d 19)
  let b := 3*singles - triples + 3*d 31
  let c := 4*(d 1 + d 4 + d 8 - d 13)
  [a+a,b+b,8*d 2+b,8*d 1+b,c+a,16*d 1,16*d 2,8*d 8+a]

def dot (n : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::l => (if (n &&& 1) = 1 then -a else a) + dot (n >>> 1) l

def envelope : List (List ℤ × List ℤ) :=
  [([8,0,0,0,0,0,0,0],[16,16,16,16,16,16,16,16]),
  ([4,-4,0,0,0,0,0,0],[16,16,16,8,16,0,16,16]),
  ([4,4,0,0,0,0,0,0],[16,16,8,16,16,16,0,16]),
  ([0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]),
  ([4,0,0,0,0,0,-4,0],[16,16,16,16,16,16,16,16]),
  ([2,-2,0,0,0,0,-2,2],[16,16,16,8,8,0,16,16]),
  ([2,2,0,0,0,0,-2,-2],[16,16,8,16,16,16,0,16]),
  ([4,0,4,0,0,0,0,0],[16,16,16,16,16,16,16,8]),
  ([2,-2,2,-2,0,0,0,0],[16,16,16,8,12,0,16,8]),
  ([2,2,2,2,0,0,0,0],[16,16,8,16,16,16,0,8]),
  ([2,0,2,0,-2,0,-2,0],[16,16,16,16,12,16,16,8]),
  ([1,-1,1,-1,-1,1,-1,1],[16,8,12,4,8,0,16,8]),
  ([1,1,1,1,-1,-1,-1,-1],[16,8,4,12,12,16,0,8]),
  ([4,0,0,0,4,0,0,0],[16,16,16,16,16,16,16,16]),
  ([2,-2,0,0,2,-2,0,0],[8,16,16,8,12,0,16,12]),
  ([2,2,0,0,2,2,0,0],[8,16,8,16,12,16,0,12]),
  ([2,0,-2,0,2,0,-2,0],[16,16,16,16,16,16,16,16]),
  ([1,-1,-1,1,1,-1,-1,1],[8,8,12,4,4,0,16,12]),
  ([1,1,-1,-1,1,1,-1,-1],[8,12,6,14,12,16,0,12]),
  ([2,0,2,0,2,0,2,0],[16,16,16,16,16,16,16,8]),
  ([1,-1,1,-1,1,-1,1,-1],[8,12,14,6,8,0,16,4]),
  ([1,1,1,1,1,1,1,1],[8,8,4,12,12,16,0,4]),
  ([2,-2,0,0,-2,2,0,0],[16,0,8,0,8,0,16,8])]

def row (r : ℕ) := envelope.getD r ([],[])
def index (v : ℕ) := ((0x18c6318c6318c6318c6318d6b18d6b18d6b18d6b18c6318c6318c6318c6318d6b18d6b18d6b18ed618c6318c6318e3118e3118d6b18d6b18ca518ca518c631d6931ca301bdcd1b16a1a507198a41882018c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318c6318e3118e3118d6b18d6b18ca518ca518c631d6931ca301bdcd1b16a1a507198a41882018c6318c6318c6318c6318c6318c6318c6318c6318c631d47518c631d4751b06c1a4691b06c1a46918c6318c6318e3118e3118d6b18d6b18ca518ca518c631d6931ca301bdcd1b16a1a507198a418820 : ℕ) >>> (5*v)) &&& 31
def choice (n : ℕ) := ((0x4104008004000400000000010d00100100100008000000004038104004000000000000000108100100300000008000008004058708000000000000000100108100300000000000004004008004300000000000400100300311d : ℕ) >>> (3*n)) &&& 7

def certifies (v : ℕ) : Bool :=
  let r := index v
  r < 23 && form v == (row r).1 &&
  (List.range 8).all fun j => decide (((row r).2.getD j 0) ≤ (pairs v).getD j 0)

def accepts (n : ℕ) : Bool :=
  (List.range 23).all fun r => decide (2*dot n (row r).1 ≤ (row r).2.getD (choice n) 0)

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

theorem verify_rows : (List.range 384).all certifies = true := by decide +kernel
theorem verify_signs : (List.range 256).all accepts = true := by decide +kernel

end Coins.Vert

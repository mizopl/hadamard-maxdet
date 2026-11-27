/-
  Hadamard51/Statements.lean: Minimal Human-Auditable Trusted Computing Base (TCB).
  ZERO internal imports; depends ONLY on Lean 4.36.0 core (Init).

  Defines:
  1. Pure integer matrix & vector primitives (`sumFin`, `matMul`, `matTranspose`, `scaleI`,
     `quadForm`, `IsSignVec`, `IsSignMat`, `IsHadamard`, `IsSkewSym`).
  2. Exact `n = 51` Hadamard MaxDet constants:
     - Public `#1` incumbent (`D1_kgrey`, `|det A| = D1_kgrey * 2^50`)
     - Ehlich (1964) global UB (`ehlichGramDet`, `D_ehlich`) and Barba (1933) UB (`D_barba`)
     - Prime-tower bases `C1 = 2^48 * 3^24` and `C2 = 2^48 * 3^29`
     - Hoffman-Singleton PSD+1 exact integer upper bound (`hosiPsdBound`)
  3. Exact graph definitions and `51 x 51` Gram matrices `G_hit1 .. G_hit5`
     (`G = 52*I - J + 4*A`) for all 5 `sq=True & HM=True` non-Ehlich perturbed-clique
     candidates above `#1`.
-/

namespace Hadamard51

/-! ## 1. Pure Integer Matrix & Vector Primitives -/

abbrev Mat (m n : Nat) := Fin m → Fin n → Int

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

def vecDot {n : Nat} (u v : Fin n → Int) : Int :=
  sumFin (fun i => u i * v i)

def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => sumFin (fun t => A i t * B t j)

def matTranspose {m n : Nat} (A : Mat m n) : Mat n m :=
  fun i j => A j i

def scaleI {n : Nat} (d : Int) : Mat n n :=
  fun i j => if i = j then d else 0

def matVec {m n : Nat} (A : Mat m n) (v : Fin n → Int) : Fin m → Int :=
  fun i => sumFin (fun j => A i j * v j)

def quadForm {n : Nat} (Q : Mat n n) (v : Fin n → Int) : Int :=
  sumFin (fun i => sumFin (fun j => v i * Q i j * v j))

def IsSignVec {n : Nat} (v : Fin n → Int) : Prop :=
  ∀ i : Fin n, v i = 1 ∨ v i = -1

def IsSignMat {m n : Nat} (M : Mat m n) : Prop :=
  ∀ (i : Fin m) (j : Fin n), M i j = 1 ∨ M i j = -1

def IsHadamard {n : Nat} (H : Mat n n) : Prop :=
  IsSignMat H ∧ matMul H (matTranspose H) = scaleI (n : Int)

def IsSkewSym {n : Nat} (S : Mat n n) : Prop :=
  ∀ (i j : Fin n), S i j = - S j i

def IsPerfectSquare (g : Nat) : Prop :=
  ∃ r : Nat, r * r = g

/-! ## 2. Exact `n = 51` Hadamard MaxDet Constants & Ehlich / Barba Formulas -/

/-- Normalized determinant `|det A| / 2^50` of public `#1` (`kgrey #3075`, `log10 = 43.34108292115729`). -/
def D1_kgrey : Nat := 19479739192299155866376989705

/-- Normalized integer floor of Ehlich (1964) global UB (`s = 6`, `[9,9,9,8,8,8]`). -/
def D_ehlich : Nat := 20256102422220979889508744582

/-- Normalized integer floor of Barba (1933) UB (`sqrt(50^50 * 101) / 2^50`). -/
def D_barba : Nat := 26601799271553655959040502765

/-- `C1` prime tower base (`v_2 >= 48, v_3 >= 24`, e.g. `48`-multiplicity `>= 24`). -/
def towerC1Base : Nat := (2 ^ 48) * (3 ^ 24)

/-- `C2` prime tower base (`v_2 >= 48, v_3 >= 29`, e.g. `48`-multiplicity `>= 29`). -/
def towerC2Base : Nat := (2 ^ 48) * (3 ^ 29)

/-- Exact Barba (1933) determinant-squared upper bound `50^50 * 101` for `n = 51`. -/
def barbaDetSq51 : Nat := (50 ^ 50) * 101

/-- Helper: product of `48 + 4 * b` over a partition list `blks`. -/
def ehlichProdD : List Nat → Nat
  | [] => 1
  | b :: bs => (48 + 4 * b) * ehlichProdD bs

/-- Helper: `sum_{i} b_i * prod_{j ≠ i} (48 + 4 * b_j)` (division-free numerator). -/
def ehlichSumBProdOther : List Nat → Nat
  | [] => 0
  | b :: bs => b * ehlichProdD bs + (48 + 4 * b) * ehlichSumBProdOther bs

/-- Exact division-free Ehlich (1964) block-clique Gram determinant `det(G(blks))` for `sum blks = 51`. -/
def ehlichGramDet (blks : List Nat) : Nat :=
  (48 ^ (51 - blks.length)) * (ehlichProdD blks - ehlichSumBProdOther blks)

/-- Exact Hoffman-Singleton PSD+1 integer bound `51 * det(52I - J + 4 A(HoSi)) = 51 * 30 * 40^21 * 60^28`. -/
def hosiPsdBound : Nat := 51 * 30 * (40 ^ 21) * (60 ^ 28)

/-! ## 3. Exact Adjacency Predicates & `51 x 51` Non-Ehlich Perturbed-Clique Grams -/

/-- Complete graph `K_m`. -/
def adjComplete {m : Nat} (i j : Fin m) : Int :=
  if i ≠ j then 1 else 0

/-- Cocktail party graph `K_m - (m/2) K_2` (`m` even; missing matching `(2r, 2r+1)`). -/
def adjCocktail {m : Nat} (i j : Fin m) : Int :=
  if i.val / 2 ≠ j.val / 2 then 1 else 0

/-- `K_9 - C_9` (9-circulant missing cycle edges `(i, i±1 mod 9)`). -/
def adjK9MinusC9 (i j : Fin 9) : Int :=
  if i ≠ j ∧ (i.val + 1) % 9 ≠ j.val ∧ (j.val + 1) % 9 ≠ i.val then 1 else 0

/-- `K_10 - Prism_5` (`Prism_5 = C_5 × K_2` on two 5-rings `0..4` and `5..9`). -/
def adjK10MinusPrism5 (i j : Fin 10) : Int :=
  let r1 := i.val / 5
  let r2 := j.val / 5
  let c1 := i.val % 5
  let c2 := j.val % 5
  let isPrismEdge :=
    (r1 = r2 ∧ ((c1 + 1) % 5 = c2 ∨ (c2 + 1) % 5 = c1)) ∨
    (r1 ≠ r2 ∧ c1 = c2)
  if i ≠ j ∧ ¬ isPrismEdge then 1 else 0

/-- Pairs of `{0..4}` in lexicographic order (`Fin 10 → Nat × Nat`) for `K_10 - Petersen = L(K_5)`. -/
def pair5 (i : Fin 10) : Nat × Nat :=
  match i.val with
  | 0 => (0, 1) | 1 => (0, 2) | 2 => (0, 3) | 3 => (0, 4)
  | 4 => (1, 2) | 5 => (1, 3) | 6 => (1, 4)
  | 7 => (2, 3) | 8 => (2, 4)
  | _ => (3, 4)

/-- `K_10 - Petersen = L(K_5)`: distinct 2-subsets of `{0..4}` that share an element. -/
def adjK10MinusPet (i j : Fin 10) : Int :=
  let (a1, b1) := pair5 i
  let (a2, b2) := pair5 j
  if i ≠ j ∧ (a1 = a2 ∨ a1 = b2 ∨ b1 = a2 ∨ b1 = b2) then 1 else 0

/-- Complete tripartite graph `K_{3,3,3}` (`9` vertices, 3 parts of size 3). -/
def adjK333 (i j : Fin 9) : Int :=
  if i.val / 3 ≠ j.val / 3 then 1 else 0

/-- Pairs of `{0..5}` in lexicographic order (`Fin 15 → Nat × Nat`) for `L(K_6)`. -/
def pair6 (i : Fin 15) : Nat × Nat :=
  match i.val with
  | 0  => (0, 1) | 1  => (0, 2) | 2  => (0, 3) | 3  => (0, 4) | 4  => (0, 5)
  | 5  => (1, 2) | 6  => (1, 3) | 7  => (1, 4) | 8  => (1, 5)
  | 9  => (2, 3) | 10 => (2, 4) | 11 => (2, 5)
  | 12 => (3, 4) | 13 => (3, 5)
  | _  => (4, 5)

/-- Line graph `L(K_6)` (`15` vertices, 8-regular). -/
def adjLK6 (i j : Fin 15) : Int :=
  let (a1, b1) := pair6 i
  let (a2, b2) := pair6 j
  if i ≠ j ∧ (a1 = a2 ∨ a1 = b2 ∨ b1 = a2 ∨ b1 = b2) then 1 else 0

/-- `Rook_{4×4}` graph (`16` vertices, 6-regular). -/
def adjRook4x4 (i j : Fin 16) : Int :=
  if i ≠ j ∧ (i.val / 4 = j.val / 4 ∨ i.val % 4 = j.val % 4) then 1 else 0

/-- Gram matrix `G = 52*I - J + 4*A` built from a symmetric `51 × 51` adjacency matrix `A`. -/
def gramFromAdj (A : Mat 51 51) : Mat 51 51 :=
  fun i j => (if i = j then 52 else 0) - 1 + 4 * A i j

/-- Helper: evaluate a block adjacency matrix on global indices `[lo, lo + m)`. -/
def onBlock {m : Nat} (lo : Nat) (A : Mat m m) (i j : Fin 51) : Int :=
  if h1 : lo ≤ i.val ∧ i.val < lo + m then
    if h2 : lo ≤ j.val ∧ j.val < lo + m then
      A ⟨i.val - lo, by omega⟩ ⟨j.val - lo, by omega⟩
    else 0
  else 0

/-- Hit #1: `6 * K_7 + (K_9 - C_9)` (`D_norm = 20095256152028919308086149120`, `log10 = 43.354596`). -/
def A_hit1 (i j : Fin 51) : Int :=
  onBlock (m := 7)  0  adjComplete i j +
  onBlock (m := 7)  7  adjComplete i j +
  onBlock (m := 7)  14 adjComplete i j +
  onBlock (m := 7)  21 adjComplete i j +
  onBlock (m := 7)  28 adjComplete i j +
  onBlock (m := 7)  35 adjComplete i j +
  onBlock (m := 9)  42 adjK9MinusC9 i j

def G_hit1 : Mat 51 51 := gramFromAdj A_hit1

/-- Hit #2: `K_8 + K_12 + (K_12 - 6M) + (K_9 - C_9) + (K_10 - Prism_5)` (`log10 = 43.347015`). -/
def A_hit2 (i j : Fin 51) : Int :=
  onBlock (m := 8)  0  adjComplete i j +
  onBlock (m := 12) 8  adjComplete i j +
  onBlock (m := 12) 20 adjCocktail i j +
  onBlock (m := 9)  32 adjK9MinusC9 i j +
  onBlock (m := 10) 41 adjK10MinusPrism5 i j

def G_hit2 : Mat 51 51 := gramFromAdj A_hit2

/-- Hit #3: `K_7 + K_12 + (K_8 - 4M) + K_{3,3,3} + L(K_6)` (`log10 = 43.343473`). -/
def A_hit3 (i j : Fin 51) : Int :=
  onBlock (m := 7)  0  adjComplete i j +
  onBlock (m := 12) 7  adjComplete i j +
  onBlock (m := 8)  19 adjCocktail i j +
  onBlock (m := 9)  27 adjK333 i j +
  onBlock (m := 15) 36 adjLK6 i j

def G_hit3 : Mat 51 51 := gramFromAdj A_hit3

/-- Hit #4: `K_7 + (K_8 - 4M) + 2*(K_10 - Pet) + Rook_{4×4}` (`log10 = 43.341513`). -/
def A_hit4 (i j : Fin 51) : Int :=
  onBlock (m := 7)  0  adjComplete i j +
  onBlock (m := 8)  7  adjCocktail i j +
  onBlock (m := 10) 15 adjK10MinusPet i j +
  onBlock (m := 10) 25 adjK10MinusPet i j +
  onBlock (m := 16) 35 adjRook4x4 i j

def G_hit4 : Mat 51 51 := gramFromAdj A_hit4

/-- Hit #5: `K_7 + (K_8 - 4M) + 2*(K_10 - Prism_5) + Rook_{4×4}` (`log10 = 43.341330`). -/
def A_hit5 (i j : Fin 51) : Int :=
  onBlock (m := 7)  0  adjComplete i j +
  onBlock (m := 8)  7  adjCocktail i j +
  onBlock (m := 10) 15 adjK10MinusPrism5 i j +
  onBlock (m := 10) 25 adjK10MinusPrism5 i j +
  onBlock (m := 16) 35 adjRook4x4 i j

def G_hit5 : Mat 51 51 := gramFromAdj A_hit5

end Hadamard51

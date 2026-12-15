/-
  Universal matrix, Gram-PSD, Gershgorin diagonal-dominance, dual 2-extendibility
  soundness, SWAP-symmetric extension bridge, and balanced d_E=2 decomposability
  theorems over Z[omega]. Pure Init (zero external dependencies, zero sorry).
-/
import MinimalTransposeDeg.ZOmega

namespace MinimalTransposeDeg

open ZOmega

/-- Finite sum over `Fin n` in `ZOmega`. -/
def finSum : (n : Nat) → (Fin n → ZOmega) → ZOmega
  | 0, _ => 0
  | n + 1, f => finSum n (fun i => f i.castSucc) + f (Fin.last n)

/-- Finite sum over `Fin n` in `Int`. -/
def finSumInt : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | n + 1, f => finSumInt n (fun i => f i.castSucc) + f (Fin.last n)

theorem finSum_congr {n : Nat} {f g : Fin n → ZOmega} (h : ∀ i, f i = g i) :
    finSum n f = finSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSumInt_congr {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i = g i) :
    finSumInt n f = finSumInt n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumInt]
    rw [ih (fun i => h i.castSucc), h (Fin.last n)]

theorem finSum_zero (n : Nat) : finSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ih, ZOmega.add_zero]

theorem finSumInt_zero (n : Nat) : finSumInt n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumInt, ih]

theorem finSum_add {n : Nat} (f g : Fin n → ZOmega) :
    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    rw [ZOmega.add_assoc, ← ZOmega.add_assoc (finSum n (fun i => g i.castSucc)),
        ZOmega.add_comm (finSum n (fun i => g i.castSucc)),
        ZOmega.add_assoc, ← ZOmega.add_assoc]

theorem finSumInt_add {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i + g i) = finSumInt n f + finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih]; omega

theorem finSumInt_sub {n : Nat} (f g : Fin n → Int) :
    finSumInt n (fun i => f i - g i) = finSumInt n f - finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih]; omega

theorem finSumInt_neg {n : Nat} (f : Fin n → Int) :
    finSumInt n (fun i => -f i) = -finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [ih]; omega

theorem finSumInt_nonneg {n : Nat} {f : Fin n → Int} (h : ∀ i, 0 ≤ f i) :
    0 ≤ finSumInt n f := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSumInt_le {n : Nat} {f g : Fin n → Int} (h : ∀ i, f i ≤ g i) :
    finSumInt n f ≤ finSumInt n g := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega

theorem finSum_mul_left {n : Nat} (c : ZOmega) (f : Fin n → ZOmega) :
    c * finSum n f = finSum n (fun i => c * f i) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ZOmega.left_distrib, ih]

theorem finSum_mul_right {n : Nat} (f : Fin n → ZOmega) (c : ZOmega) :
    finSum n f * c = finSum n (fun i => f i * c) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih =>
    simp only [finSum]
    rw [ZOmega.right_distrib, ih]

theorem finSum_smul {n : Nat} (k : Int) (f : Fin n → ZOmega) :
    ZOmega.smul k (finSum n f) = finSum n (fun i => ZOmega.smul k (f i)) := by
  induction n with
  | zero =>
    apply ZOmega.ext <;> simp [finSum, ZOmega.smul]
  | succ n ih =>
    simp only [finSum]
    rw [ZOmega.smul_add, ih]

theorem finSumInt_mul_left {n : Nat} (k : Int) (f : Fin n → Int) :
    k * finSumInt n f = finSumInt n (fun i => k * f i) := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [Int.mul_add, ih]

theorem finSumInt_mul_right {n : Nat} (f : Fin n → Int) (k : Int) :
    finSumInt n f * k = finSumInt n (fun i => f i * k) := by
  induction n with
  | zero => simp [finSumInt]
  | succ n ih =>
    simp only [finSumInt]
    rw [Int.add_mul, ih]

theorem conj_finSum {n : Nat} (f : Fin n → ZOmega) :
    ZOmega.conj (finSum n f) = finSum n (fun i => ZOmega.conj (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum]
    rw [ZOmega.conj_add, ih]

theorem re2_finSum {n : Nat} (f : Fin n → ZOmega) :
    ZOmega.re2 (finSum n f) = finSumInt n (fun i => ZOmega.re2 (f i)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSum, finSumInt]
    rw [ZOmega.re2_add, ih]

theorem finSum_swap {m n : Nat} (f : Fin m → Fin n → ZOmega) :
    finSum m (fun i => finSum n (fun j => f i j)) =
    finSum n (fun j => finSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSum]
    exact (finSum_zero n).symm
  | succ m ih =>
    simp only [finSum]
    rw [ih, ← finSum_add]

theorem finSumInt_swap {m n : Nat} (f : Fin m → Fin n → Int) :
    finSumInt m (fun i => finSumInt n (fun j => f i j)) =
    finSumInt n (fun j => finSumInt m (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [finSumInt]
    exact (finSumInt_zero n).symm
  | succ m ih =>
    simp only [finSumInt]
    rw [ih, ← finSumInt_add]

theorem finSumInt_ite_eq {n : Nat} (i₀ : Fin n) (f : Fin n → Int) :
    finSumInt n (fun i => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSumInt]
    by_cases hlast : Fin.last n = i₀
    · have hprev : finSumInt n (fun i => if i.castSucc = i₀ then f i.castSucc else 0) = 0 := by
        calc
          finSumInt n (fun i => if i.castSucc = i₀ then f i.castSucc else 0)
              = finSumInt n (fun _ => 0) := by
                apply finSumInt_congr; intro i
                have hne : i.castSucc ≠ i₀ := by rw [← hlast]; exact Fin.ne_of_lt i.is_lt
                simp [hne]
          _ = 0 := finSumInt_zero n
      rw [hprev]; simp [hlast]
    · have hlt : i₀.val < n := by
        have h1 := i₀.is_lt
        have h2 : i₀.val ≠ n := fun hv => hlast (Fin.ext hv.symm)
        omega
      let j₀ : Fin n := ⟨i₀.val, hlt⟩
      have hcast : j₀.castSucc = i₀ := Fin.ext rfl
      have hprev : finSumInt n (fun i => if i.castSucc = i₀ then f i.castSucc else 0) = f j₀.castSucc := by
        have hih := ih j₀ (fun i => f i.castSucc)
        rw [← hih]
        apply finSumInt_congr
        intro i
        by_cases hij : i = j₀
        · subst hij; simp [hcast]
        · have hne : i.castSucc ≠ i₀ := fun heq => hij (Fin.ext (by
            have hv : i.castSucc.val = i₀.val := congrArg Fin.val heq
            exact hv))
          simp [hij, hne]
      rw [hprev, hcast]; simp [hlast]

/-! ### Matrices over Z[omega] -/

abbrev Mat (m n : Nat) := Fin m → Fin n → ZOmega

def matMul {m k n : Nat} (A : Mat m k) (B : Mat k n) : Mat m n :=
  fun i j => finSum k (fun r => A i r * B r j)

def matDag {m n : Nat} (A : Mat m n) : Mat n m :=
  fun i j => ZOmega.conj (A j i)

def matAdd {m n : Nat} (A B : Mat m n) : Mat m n :=
  fun i j => A i j + B i j

def matSmul {m n : Nat} (c : Int) (A : Mat m n) : Mat m n :=
  fun i j => ZOmega.smul c (A i j)

def matTrace {n : Nat} (A : Mat n n) : ZOmega :=
  finSum n (fun i => A i i)

def quadForm {n : Nat} (M : Mat n n) (x : Fin n → ZOmega) : ZOmega :=
  finSum n (fun i => finSum n (fun j => ZOmega.conj (x i) * M i j * x j))

theorem quadForm_add {n : Nat} (A B : Mat n n) (x : Fin n → ZOmega) :
    quadForm (matAdd A B) x = quadForm A x + quadForm B x := by
  unfold quadForm matAdd
  rw [← finSum_add]
  apply finSum_congr; intro i
  rw [← finSum_add]
  apply finSum_congr; intro j
  rw [ZOmega.left_distrib, ZOmega.right_distrib]

/-- A matrix `M` is Gram-PSD if it is a nonnegative integer linear combination of rank-1 outer products. -/
def IsGramPSD {n : Nat} (M : Mat n n) : Prop :=
  ∃ (R : Nat) (w : Fin R → Int) (v : Fin R → Fin n → ZOmega),
    (∀ r, 0 ≤ w r) ∧
    (∀ i j, M i j = finSum R (fun r => ZOmega.smul (w r) (v r i * ZOmega.conj (v r j))))

/-- Any product `R * R^dag` is Gram-PSD. -/
theorem matMul_dag_isGramPSD {n m : Nat} (R : Mat n m) :
    IsGramPSD (matMul R (matDag R)) := by
  refine ⟨m, fun _ => 1, fun r i => R i r, fun _ => by simp, ?_⟩
  intro i j
  unfold matMul matDag
  apply finSum_congr; intro r
  apply ZOmega.ext <;> simp [ZOmega.smul]

/-- Theorem L1: Every Gram-PSD matrix has nonnegative quadratic form `re2(x^dag M x) >= 0`. -/
theorem gram_quadform_nonneg {n : Nat} {M : Mat n n} (hM : IsGramPSD M)
    (x : Fin n → ZOmega) : 0 ≤ ZOmega.re2 (quadForm M x) := by
  rcases hM with ⟨R, w, v, hw, hdef⟩
  have h1 : quadForm M x =
      finSum R (fun r => ZOmega.smul (w r)
        (ZOmega.conj (finSum n (fun i => ZOmega.conj (v r i) * x i)) *
          finSum n (fun j => ZOmega.conj (v r j) * x j))) := by
    unfold quadForm
    have hstep1 : finSum n (fun i => finSum n (fun j => ZOmega.conj (x i) * M i j * x j)) =
        finSum n (fun i => finSum n (fun j => finSum R (fun r =>
          ZOmega.smul (w r) ((ZOmega.conj (x i) * v r i) * (ZOmega.conj (v r j) * x j))))) := by
      apply finSum_congr; intro i; apply finSum_congr; intro j
      rw [hdef i j, finSum_mul_left, finSum_mul_right]
      apply finSum_congr; intro r
      rw [← ZOmega.smul_mul_right, ← ZOmega.smul_mul_left]
      congr 1
      rw [ZOmega.mul_assoc (ZOmega.conj (x i)), ZOmega.mul_assoc (ZOmega.conj (x i)),
          ZOmega.mul_assoc (v r i)]
    rw [hstep1]
    have hswap1 : ∀ i,
        finSum n (fun j => finSum R (fun r =>
          ZOmega.smul (w r) ((ZOmega.conj (x i) * v r i) * (ZOmega.conj (v r j) * x j)))) =
        finSum R (fun r => finSum n (fun j =>
          ZOmega.smul (w r) ((ZOmega.conj (x i) * v r i) * (ZOmega.conj (v r j) * x j)))) :=
      fun i => finSum_swap _
    rw [finSum_congr hswap1, finSum_swap]
    apply finSum_congr; intro r
    have hfactor : finSum n (fun i => finSum n (fun j =>
        ZOmega.smul (w r) ((ZOmega.conj (x i) * v r i) * (ZOmega.conj (v r j) * x j)))) =
        ZOmega.smul (w r) (finSum n (fun i => finSum n (fun j =>
          (ZOmega.conj (x i) * v r i) * (ZOmega.conj (v r j) * x j)))) := by
      rw [finSum_smul]
      apply finSum_congr; intro i
      rw [finSum_smul]
    rw [hfactor]
    congr 1
    rw [conj_finSum, finSum_mul_right]
    apply finSum_congr; intro i
    rw [finSum_mul_left]
    apply finSum_congr; intro j
    rw [ZOmega.conj_mul, ZOmega.conj_conj, ZOmega.mul_comm (v r i) (ZOmega.conj (x i))]
  rw [h1, re2_finSum]
  apply finSumInt_nonneg
  intro r
  rw [ZOmega.re2_smul, ZOmega.conj_mul_self_re2]
  exact Int.mul_nonneg (hw r) (Int.mul_nonneg (by omega) (ZOmega.norm2_nonneg _))

/-- Row-plus-column L1 diagonal dominance predicate over Z[omega]. -/
def IsL1DiagDom {n : Nat} (E : Mat n n) : Prop :=
  (∀ i, (E i i).b = 0) ∧
  (∀ i,
    finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound) +
    finSumInt n (fun j => if j = i then 0 else (E j i).l1Bound) ≤ 2 * (E i i).a)

/-- Theorem L2: Every L1-diagonally-dominant matrix over Z[omega] has nonnegative quadratic form. -/
theorem diag_dom_quadform_nonneg {n : Nat} {E : Mat n n} (hE : IsL1DiagDom E)
    (x : Fin n → ZOmega) : 0 ≤ ZOmega.re2 (quadForm E x) := by
  rcases hE with ⟨hdiag_real, hdom⟩
  unfold quadForm
  rw [re2_finSum]
  have hrow : ∀ i,
      ZOmega.re2 (finSum n (fun j => ZOmega.conj (x i) * E i j * x j)) =
      finSumInt n (fun j => ZOmega.re2 (ZOmega.conj (x i) * E i j * x j)) :=
    fun i => re2_finSum _
  rw [finSumInt_congr hrow]
  have hterm : ∀ i j,
      (if j = i then 2 * (E i i).a * (x i).norm2
       else -((E i j).l1Bound * ((x i).norm2 + (x j).norm2))) ≤
      ZOmega.re2 (ZOmega.conj (x i) * E i j * x j) := by
    intro i j
    by_cases hji : j = i
    · subst hji
      simp only [ite_true]
      have hval : (ZOmega.conj (x j) * E j j * x j).re2 = 2 * (E j j).a * (x j).norm2 := by
        let d := (E j j).a
        have hEi : E j j = ZOmega.smul d 1 := by
          apply ZOmega.ext <;> simp [ZOmega.smul, hdiag_real j, d]
        calc
          (ZOmega.conj (x j) * E j j * x j).re2
              = (ZOmega.conj (x j) * ZOmega.smul d 1 * x j).re2 := by rw [hEi]
          _ = (ZOmega.smul d (ZOmega.conj (x j) * 1) * x j).re2 := by
                rw [← ZOmega.smul_mul_right]
          _ = (ZOmega.smul d (ZOmega.conj (x j) * x j)).re2 := by
                rw [ZOmega.mul_one, ← ZOmega.smul_mul_left]
          _ = d * (2 * (x j).norm2) := by
                rw [ZOmega.re2_smul, ZOmega.conj_mul_self_re2]
          _ = 2 * d * (x j).norm2 := by
                rw [← Int.mul_assoc, Int.mul_comm d 2]
      rw [hval]
      exact Int.le_refl _
    · simp only [hji, ite_false]
      exact ZOmega.neg_l1Bound_le_re2_mul_conj (E i j) (x i) (x j)
  have hlb :
      finSumInt n (fun i => finSumInt n (fun j =>
        if j = i then 2 * (E i i).a * (x i).norm2
        else -((E i j).l1Bound * ((x i).norm2 + (x j).norm2)))) ≤
      finSumInt n (fun i => finSumInt n (fun j =>
        ZOmega.re2 (ZOmega.conj (x i) * E i j * x j))) :=
    finSumInt_le (fun i => finSumInt_le (fun j => hterm i j))
  have hsplit :
      finSumInt n (fun i => finSumInt n (fun j =>
        if j = i then 2 * (E i i).a * (x i).norm2
        else -((E i j).l1Bound * ((x i).norm2 + (x j).norm2)))) =
      finSumInt n (fun i =>
        (2 * (E i i).a -
          (finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound) +
           finSumInt n (fun j => if j = i then 0 else (E j i).l1Bound))) * (x i).norm2) := by
    have h1 : ∀ i j,
        (if j = i then 2 * (E i i).a * (x i).norm2
         else -((E i j).l1Bound * ((x i).norm2 + (x j).norm2))) =
        (if j = i then 2 * (E i i).a * (x i).norm2 else 0) +
        (-(if j = i then 0 else (E i j).l1Bound * (x i).norm2) +
         -(if j = i then 0 else (E i j).l1Bound * (x j).norm2)) := by
      intro i j
      by_cases hji : j = i
      · simp [hji]
      · simp [hji, Int.mul_add]; omega
    rw [finSumInt_congr (fun i => finSumInt_congr (fun j => h1 i j))]
    have h2 : ∀ i,
        finSumInt n (fun j =>
          (if j = i then 2 * (E i i).a * (x i).norm2 else 0) +
          (-(if j = i then 0 else (E i j).l1Bound * (x i).norm2) +
           -(if j = i then 0 else (E i j).l1Bound * (x j).norm2))) =
        2 * (E i i).a * (x i).norm2 -
        finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound) * (x i).norm2 -
        finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound * (x j).norm2) := by
      intro i
      rw [finSumInt_add, finSumInt_add, finSumInt_neg, finSumInt_neg]
      rw [finSumInt_ite_eq i (fun _ => 2 * (E i i).a * (x i).norm2)]
      have hr : finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound * (x i).norm2) =
          finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound) * (x i).norm2 := by
        rw [finSumInt_mul_right]
        apply finSumInt_congr; intro j
        by_cases hji : j = i <;> simp [hji]
      rw [hr]; omega
    rw [finSumInt_congr h2]
    rw [finSumInt_sub, finSumInt_sub]
    have hcol :
        finSumInt n (fun i => finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound * (x j).norm2)) =
        finSumInt n (fun i => finSumInt n (fun j => if j = i then 0 else (E j i).l1Bound) * (x i).norm2) := by
      rw [finSumInt_swap]
      apply finSumInt_congr; intro j
      rw [finSumInt_mul_right]
      apply finSumInt_congr; intro i
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji]
    rw [hcol]
    rw [← finSumInt_sub, ← finSumInt_sub]
    apply finSumInt_congr; intro i
    rw [Int.sub_mul, Int.add_mul]
    omega
  have hpos : 0 ≤ finSumInt n (fun i =>
      (2 * (E i i).a -
        (finSumInt n (fun j => if j = i then 0 else (E i j).l1Bound) +
         finSumInt n (fun j => if j = i then 0 else (E j i).l1Bound))) * (x i).norm2) := by
    apply finSumInt_nonneg; intro i
    have hdi := hdom i
    exact Int.mul_nonneg (by omega) (ZOmega.norm2_nonneg (x i))
  rw [← hsplit] at hpos
  exact Int.le_trans hpos hlb

/-- Theorem L3: `R * R^dag + E` with L1-diagonally-dominant `E` is PSD. -/
theorem cholesky_plus_diag_dom_nonneg {n m : Nat} (M : Mat n n) (R : Mat n m) (E : Mat n n)
    (hsplit : ∀ i j, M i j = matAdd (matMul R (matDag R)) E i j)
    (hE : IsL1DiagDom E) (x : Fin n → ZOmega) :
    0 ≤ ZOmega.re2 (quadForm M x) := by
  have heq : quadForm M x = quadForm (matAdd (matMul R (matDag R)) E) x := by
    unfold quadForm
    apply finSum_congr; intro i; apply finSum_congr; intro j
    rw [hsplit i j]
  rw [heq, quadForm_add, ZOmega.re2_add]
  have h1 := gram_quadform_nonneg (matMul_dag_isGramPSD R) x
  have h2 := diag_dom_quadform_nonneg hE x
  omega

/-- Theorem L4: Hilbert-Schmidt inner product of two Gram-PSD matrices is nonnegative. -/
theorem gram_hs_inner_nonneg {n : Nat} {A B : Mat n n}
    (hA : IsGramPSD A) (hB : IsGramPSD B) :
    0 ≤ ZOmega.re2 (matTrace (matMul A B)) := by
  rcases hA with ⟨Ra, wa, va, hwa, hdefA⟩
  rcases hB with ⟨Rb, wb, vb, hwb, hdefB⟩
  have h1 : matTrace (matMul A B) =
      finSum Ra (fun r => finSum Rb (fun s =>
        ZOmega.smul (wa r * wb s)
          (ZOmega.conj (finSum n (fun i => ZOmega.conj (va r i) * vb s i)) *
            finSum n (fun j => ZOmega.conj (va r j) * vb s j)))) := by
    unfold matTrace matMul
    have hs1 :
        finSum n (fun i => finSum n (fun j => A i j * B j i)) =
        finSum n (fun i => finSum n (fun j =>
          finSum Ra (fun r => finSum Rb (fun s =>
            ZOmega.smul (wa r * wb s)
              ((va r i * ZOmega.conj (vb s i)) * (ZOmega.conj (va r j) * vb s j)))))) := by
      apply finSum_congr; intro i; apply finSum_congr; intro j
      rw [hdefA i j, hdefB j i, finSum_mul_right]
      apply finSum_congr; intro r
      rw [finSum_mul_left]
      apply finSum_congr; intro s
      have hsm : ∀ k1 k2 (z1 z2 : ZOmega),
          ZOmega.smul k1 z1 * ZOmega.smul k2 z2 = ZOmega.smul (k1 * k2) (z1 * z2) := by
        intro k1 k2 z1 z2
        rw [← ZOmega.smul_mul_left, ← ZOmega.smul_mul_right]
        cases (z1 * z2) with | mk xa xb =>
        apply ZOmega.ext <;> simp [ZOmega.smul, Int.mul_assoc]
      rw [hsm]
      congr 1
      -- (va r i * conj(va r j)) * (vb s j * conj(vb s i)) = (va r i * conj(vb s i)) * (conj(va r j) * vb s j)
      have hrearr : ∀ a b c d : ZOmega, (a * b) * (c * d) = (a * d) * (b * c) := by
        intro a b c d
        rw [ZOmega.mul_assoc a b (c * d), ← ZOmega.mul_assoc b c d,
            ZOmega.mul_comm (b * c) d, ← ZOmega.mul_assoc a d (b * c)]
      exact hrearr _ _ _ _
    rw [hs1]
    have hm1 : ∀ i,
        finSum n (fun j => finSum Ra (fun r => finSum Rb (fun s =>
          ZOmega.smul (wa r * wb s)
            ((va r i * ZOmega.conj (vb s i)) * (ZOmega.conj (va r j) * vb s j))))) =
        finSum Ra (fun r => finSum Rb (fun s => finSum n (fun j =>
          ZOmega.smul (wa r * wb s)
            ((va r i * ZOmega.conj (vb s i)) * (ZOmega.conj (va r j) * vb s j))))) := by
      intro i
      rw [finSum_swap]
      apply finSum_congr; intro r
      exact finSum_swap _
    rw [finSum_congr hm1, finSum_swap]
    apply finSum_congr; intro r
    rw [finSum_swap]
    apply finSum_congr; intro s
    have hfac :
        finSum n (fun i => finSum n (fun j =>
          ZOmega.smul (wa r * wb s)
            ((va r i * ZOmega.conj (vb s i)) * (ZOmega.conj (va r j) * vb s j)))) =
        ZOmega.smul (wa r * wb s) (finSum n (fun i => finSum n (fun j =>
          (va r i * ZOmega.conj (vb s i)) * (ZOmega.conj (va r j) * vb s j)))) := by
      rw [finSum_smul]
      apply finSum_congr; intro i
      rw [finSum_smul]
    rw [hfac]
    congr 1
    rw [conj_finSum, finSum_mul_right]
    apply finSum_congr; intro i
    rw [finSum_mul_left]
    apply finSum_congr; intro j
    rw [ZOmega.conj_mul, ZOmega.conj_conj]
  rw [h1, re2_finSum]
  apply finSumInt_nonneg; intro r
  rw [re2_finSum]
  apply finSumInt_nonneg; intro s
  rw [ZOmega.re2_smul, ZOmega.conj_mul_self_re2]
  exact Int.mul_nonneg (Int.mul_nonneg (hwa r) (hwb s))
    (Int.mul_nonneg (by omega) (ZOmega.norm2_nonneg _))

/-! ### Dual 2-Extendibility Soundness Theorem (Theorem L5) -/

/-- Partial trace over `E2` of a tripartite matrix on `A x E1 x E2`. -/
def ptraceE2 {dA dE : Nat} (X : Mat (dA * dE * dE) (dA * dE * dE)) :
    Mat (dA * dE) (dA * dE) :=
  fun r c =>
    if _hE : 0 < dE then
      finSum dE (fun e2 =>
        let r3 : Fin (dA * dE * dE) := ⟨r.val * dE + e2.val, by
          have hr := r.is_lt; have he := e2.is_lt
          have h1 : (r.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE hr
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
        let c3 : Fin (dA * dE * dE) := ⟨c.val * dE + e2.val, by
          have hc := c.is_lt; have he := e2.is_lt
          have h1 : (c.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE hc
          rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩
        X r3 c3)
    else 0

private theorem div_lt_of_lt_mul_right {x a b : Nat} (h : x < a * b) : x / b < a := by
  exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact h)

/-- Partial trace over `E1` of a tripartite matrix on `A x E1 x E2`. -/
def ptraceE1 {dA dE : Nat} (X : Mat (dA * dE * dE) (dA * dE * dE)) :
    Mat (dA * dE) (dA * dE) :=
  fun r c =>
    if hE : 0 < dE then
      let a := r.val / dE; let e2 := r.val % dE
      let ap := c.val / dE; let e2p := c.val % dE
      finSum dE (fun e1 =>
        let r3 : Fin (dA * dE * dE) := ⟨(a * dE + e1.val) * dE + e2, by
          have ha : a < dA := div_lt_of_lt_mul_right r.is_lt
          have he1 := e1.is_lt
          have he2 : e2 < dE := Nat.mod_lt _ hE
          have h1 : (a + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE ha
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : a * dE + e1.val < dA * dE := by omega
          have h3 : (a * dE + e1.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE h2
          rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩
        let c3 : Fin (dA * dE * dE) := ⟨(ap * dE + e1.val) * dE + e2p, by
          have hap : ap < dA := div_lt_of_lt_mul_right c.is_lt
          have he1 := e1.is_lt
          have he2p : e2p < dE := Nat.mod_lt _ hE
          have h1 : (ap + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE hap
          rw [Nat.add_mul, Nat.one_mul] at h1
          have h2 : ap * dE + e1.val < dA * dE := by omega
          have h3 : (ap * dE + e1.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE h2
          rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩
        X r3 c3)
    else 0

/--
  Theorem L5 (Abstract Dual 2-Extendibility Soundness):
  If a scaled lift `Q • L_E(W)` (with `Q > 0`) is Gram-PSD, and `X` is any Gram-PSD matrix
  satisfying `Tr(L_E(W) X) = Tr(W J) + Tr(W J)`, then `re2(Tr(W J)) >= 0`.
  Hence `re2(Tr(W J)) < 0` proves `J` has no Gram-PSD symmetric 2-extension.
-/
theorem not_two_extendible_of_witness {n N : Nat} {Q : Int} (hQ : 0 < Q)
    (W J : Mat n n) (LW : Mat N N)
    (hLW_psd : IsGramPSD (matSmul Q LW))
    (hneg : ZOmega.re2 (matTrace (matMul W J)) < 0) :
    ¬ ∃ (X : Mat N N), IsGramPSD X ∧
        matTrace (matMul LW X) = matTrace (matMul W J) + matTrace (matMul W J) := by
  rintro ⟨X, hX_psd, htr⟩
  have hnn : 0 ≤ ZOmega.re2 (matTrace (matMul (matSmul Q LW) X)) :=
    gram_hs_inner_nonneg hLW_psd hX_psd
  have hsm : matTrace (matMul (matSmul Q LW) X) = ZOmega.smul Q (matTrace (matMul LW X)) := by
    unfold matTrace matMul matSmul
    rw [finSum_smul]
    apply finSum_congr; intro i
    rw [finSum_smul]
    apply finSum_congr; intro j
    rw [← ZOmega.smul_mul_left]
  rw [hsm, htr, ZOmega.re2_smul, ZOmega.re2_add] at hnn
  have h2neg : ZOmega.re2 (matTrace (matMul W J)) + ZOmega.re2 (matTrace (matMul W J)) < 0 := by omega
  have hprod : Q * (ZOmega.re2 (matTrace (matMul W J)) + ZOmega.re2 (matTrace (matMul W J))) < 0 := by
    have := Int.mul_lt_mul_of_pos_left h2neg hQ
    simp at this
    exact this
  omega

/-! ### Balanced d_E = 2 Decomposability Identity (Theorem L6 / Proposition 3) -/

/-- Block-matrix constructor `[[A, B], [C, D]]` in `A x E` ordering (`Fin (d * 2)`). -/
def block2 {d : Nat} (A B C D : Mat d d) : Mat (d * 2) (d * 2) :=
  fun r c =>
    let a : Fin d := ⟨r.val / 2, div_lt_of_lt_mul_right r.is_lt⟩
    let ap : Fin d := ⟨c.val / 2, div_lt_of_lt_mul_right c.is_lt⟩
    match r.val % 2, c.val % 2 with
    | 0, 0 => A a ap
    | 0, _ => B a ap
    | _, 0 => C a ap
    | _, _ => D a ap

/-- Partial transpose on the qubit factor `E = C^2` of a `d x 2` matrix. -/
def ptQubit {d : Nat} (M : Mat (d * 2) (d * 2)) : Mat (d * 2) (d * 2) :=
  fun r c =>
    let a := r.val / 2; let e := r.val % 2
    let ap := c.val / 2; let ep := c.val % 2
    have ha : a < d := div_lt_of_lt_mul_right r.is_lt
    have hap : ap < d := div_lt_of_lt_mul_right c.is_lt
    have hr' : a * 2 + ep < d * 2 := by
      have : ep < 2 := Nat.mod_lt _ (by omega)
      omega
    have hc' : ap * 2 + e < d * 2 := by
      have : e < 2 := Nat.mod_lt _ (by omega)
      omega
    M ⟨a * 2 + ep, hr'⟩ ⟨ap * 2 + e, hc'⟩

def matId (d : Nat) : Mat d d := fun i j => if i = j then 1 else 0

theorem ptQubit_block2 {d : Nat} (A B C D : Mat d d) (r c : Fin (d * 2)) :
    ptQubit (block2 A B C D) r c = block2 A C B D r c := by
  unfold ptQubit block2
  have hrm : (r.val / 2 * 2 + c.val % 2) % 2 = c.val % 2 := by omega
  have hcm : (c.val / 2 * 2 + r.val % 2) % 2 = r.val % 2 := by omega
  have hr2 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hc2 : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  dsimp only
  rw [hrm, hcm]
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp only [hr0, hc0]; congr 1 <;> (apply Fin.ext; dsimp; omega)
  · simp only [hr0, hc1]; congr 1 <;> (apply Fin.ext; dsimp; omega)
  · simp only [hr1, hc0]; congr 1 <;> (apply Fin.ext; dsimp; omega)
  · simp only [hr1, hc1]; congr 1 <;> (apply Fin.ext; dsimp; omega)

/--
  Theorem L6 (Balanced d_E = 2 Exact Decomposability Identity):
  For ANY `d x d` matrix `B` over `Z[omega]`,
    `2 * [[I, B], [B^dag, I]] = P + Q^{T_E} + R`
  where `P`, `Q` are explicitly Gram-PSD and `R = diag(2I - B B^dag - B^dag B, 0)`.
-/
theorem balanced_dE2_decomposable_identity {d : Nat} (B : Mat d d) :
    let I := matId d
    let BBd := matMul B (matDag B)
    let BdB := matMul (matDag B) B
    let W := block2 I B (matDag B) I
    let P := block2 BBd B (matDag B) I
    let Q := block2 BdB (matDag B) B I
    let R := block2 (fun i j => ZOmega.smul 2 (I i j) - BBd i j - BdB i j)
                    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    ∀ r c, matSmul 2 W r c = matAdd (matAdd P (ptQubit Q)) R r c := by
  intro I BBd BdB W P Q R r c
  dsimp only [W, P, Q, R, matSmul, matAdd]
  rw [ptQubit_block2]
  dsimp only [block2]
  have hr2 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hc2 : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp only [hr0, hc0]
    cases I ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ia ib =>
    cases BBd ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk xa xb =>
    cases BdB ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ya yb =>
    apply ZOmega.ext <;> simp [ZOmega.smul] <;> omega
  · simp only [hr0, hc1]
    cases B ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ba bb =>
    apply ZOmega.ext <;> simp [ZOmega.smul] <;> omega
  · simp only [hr1, hc0]
    cases matDag B ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ba bb =>
    apply ZOmega.ext <;> simp [ZOmega.smul] <;> omega
  · simp only [hr1, hc1]
    cases I ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ia ib =>
    apply ZOmega.ext <;> simp [ZOmega.smul] <;> omega

/-! ### SWAP-Symmetric Extension Bridge (Theorem L7 / Step 7 of Theorem 2) -/

/-- Swap operator action on indices of `A x E1 x E2`. -/
def swapIdx {dA dE : Nat} (hE : 0 < dE) (r : Fin (dA * dE * dE)) : Fin (dA * dE * dE) :=
  let e2 := r.val % dE
  let ae1 := r.val / dE
  let e1 := ae1 % dE
  let a := ae1 / dE
  ⟨(a * dE + e2) * dE + e1, by
    have hae1 : ae1 < dA * dE := div_lt_of_lt_mul_right r.is_lt
    have ha : a < dA := div_lt_of_lt_mul_right hae1
    have he1 : e1 < dE := Nat.mod_lt _ hE
    have he2 : e2 < dE := Nat.mod_lt _ hE
    have h1 : (a + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE ha
    rw [Nat.add_mul, Nat.one_mul] at h1
    have h2 : a * dE + e2 < dA * dE := by omega
    have h3 : (a * dE + e2 + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE h2
    rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩

private theorem div_mul_add_right {a b d : Nat} (hd : 0 < d) (hb : b < d) :
    (a * d + b) / d = a := by
  rw [Nat.mul_comm a d, Nat.mul_add_div hd, Nat.div_eq_of_lt hb, Nat.add_zero]

private theorem mod_mul_add_right {a b d : Nat} (hb : b < d) :
    (a * d + b) % d = b := by
  rw [Nat.mul_comm a d, Nat.mul_add_mod, Nat.mod_eq_of_lt hb]

/--
  Theorem L7 (SWAP-Invariance Implies Identical Marginals):
  If a tripartite matrix `M` on `A x E1 x E2` is SWAP-invariant
  (`M (swapIdx r) (swapIdx c) = M r c`), then `Tr_{E2}(M) = Tr_{E1}(M)` identically!
-/
theorem swap_invariant_marginals_eq {dA dE : Nat} (hE : 0 < dE)
    (M : Mat (dA * dE * dE) (dA * dE * dE))
    (hswap : ∀ r c, M (swapIdx hE r) (swapIdx hE c) = M r c) :
    ∀ r c, ptraceE2 M r c = ptraceE1 M r c := by
  intro r c
  unfold ptraceE2 ptraceE1
  simp only [hE, dite_true]
  apply finSum_congr; intro e
  have hstep := hswap
    ⟨(r.val / dE * dE + e.val) * dE + r.val % dE, by
      have ha : r.val / dE < dA := div_lt_of_lt_mul_right r.is_lt
      have he := e.is_lt
      have hm : r.val % dE < dE := Nat.mod_lt _ hE
      have h1 : (r.val / dE + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE ha
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : r.val / dE * dE + e.val < dA * dE := by omega
      have h3 : (r.val / dE * dE + e.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE h2
      rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩
    ⟨(c.val / dE * dE + e.val) * dE + c.val % dE, by
      have ha : c.val / dE < dA := div_lt_of_lt_mul_right c.is_lt
      have he := e.is_lt
      have hm : c.val % dE < dE := Nat.mod_lt _ hE
      have h1 : (c.val / dE + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE ha
      rw [Nat.add_mul, Nat.one_mul] at h1
      have h2 : c.val / dE * dE + e.val < dA * dE := by omega
      have h3 : (c.val / dE * dE + e.val + 1) * dE ≤ (dA * dE) * dE := Nat.mul_le_mul_right dE h2
      rw [Nat.add_mul, Nat.one_mul] at h3; omega⟩
  rw [← hstep]
  congr 1
  · apply Fin.ext
    simp only [swapIdx]
    rw [div_mul_add_right hE (Nat.mod_lt _ hE), mod_mul_add_right (Nat.mod_lt _ hE)]
    rw [div_mul_add_right hE e.is_lt, mod_mul_add_right e.is_lt]
    have hrec : r.val / dE * dE + r.val % dE = r.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod r.val dE
    rw [hrec]
  · apply Fin.ext
    simp only [swapIdx]
    rw [div_mul_add_right hE (Nat.mod_lt _ hE), mod_mul_add_right (Nat.mod_lt _ hE)]
    rw [div_mul_add_right hE e.is_lt, mod_mul_add_right e.is_lt]
    have hrec : c.val / dE * dE + c.val % dE = c.val := by
      rw [Nat.mul_comm]; exact Nat.div_add_mod c.val dE
    rw [hrec]

/-- Lifted dual operator `L_E(W) = W_{AE1} ⊗ I_{E2} + I_{E1} ⊗ W_{AE2}` on `A x E1 x E2`. -/
def liftLE {dA dE : Nat} (W : Mat (dA * dE) (dA * dE)) :
    Mat (dA * dE * dE) (dA * dE * dE) :=
  fun r c =>
    if hE : 0 < dE then
      let e2 := r.val % dE; let e2p := c.val % dE
      let ae1 := r.val / dE; let ae1p := c.val / dE
      let e1 := ae1 % dE; let e1p := ae1p % dE
      let a := ae1 / dE; let ap := ae1p / dE
      let t1 : ZOmega :=
        if e2 = e2p then
          W ⟨ae1, div_lt_of_lt_mul_right r.is_lt⟩ ⟨ae1p, div_lt_of_lt_mul_right c.is_lt⟩
        else 0
      let ha : a < dA := div_lt_of_lt_mul_right (div_lt_of_lt_mul_right r.is_lt)
      let hap : ap < dA := div_lt_of_lt_mul_right (div_lt_of_lt_mul_right c.is_lt)
      let he2 : e2 < dE := Nat.mod_lt _ hE
      let he2p : e2p < dE := Nat.mod_lt _ hE
      let hae2 : a * dE + e2 < dA * dE := by
        have h1 : (a + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE ha
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      let hae2p : ap * dE + e2p < dA * dE := by
        have h1 : (ap + 1) * dE ≤ dA * dE := Nat.mul_le_mul_right dE hap
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      let t2 : ZOmega :=
        if e1 = e1p then W ⟨a * dE + e2, hae2⟩ ⟨ap * dE + e2p, hae2p⟩ else 0
      t1 + t2
    else 0

private def packFin {m n : Nat} (a : Fin m) (b : Fin n) : Fin (m * n) :=
  ⟨a.val * n + b.val, by
    have ha := a.is_lt; have hb := b.is_lt
    have h1 : (a.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n ha
    rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩

private theorem finSum_cast {m n : Nat} (h : m = n) (f : Fin m → ZOmega) :
    finSum m f = finSum n (fun i => f ⟨i.val, h ▸ i.is_lt⟩) := by
  subst h; rfl

private theorem finSum_add_split (p q : Nat) (g : Fin (p + q) → ZOmega) :
    finSum (p + q) g =
    finSum p (fun i => g ⟨i.val, by omega⟩) +
    finSum q (fun j => g ⟨p + j.val, by omega⟩) := by
  induction q with
  | zero =>
    simp only [finSum, ZOmega.add_zero]
    apply finSum_congr; intro i; rfl
  | succ q ihq =>
    have hstep : p + (q + 1) = (p + q) + 1 := by omega
    rw [finSum_cast hstep]
    simp only [finSum]
    have h1 := ihq (fun i => g ⟨i.val, by omega⟩)
    have hcongr : finSum (p + q) (fun i => g ⟨i.castSucc.val, by omega⟩) =
        finSum (p + q) (fun i => g ⟨i.val, by omega⟩) :=
      finSum_congr (fun _ => rfl)
    rw [hcongr, h1, ZOmega.add_assoc]
    rfl

private theorem finSum_ite_eq_z {n : Nat} (i₀ : Fin n) (f : Fin n → ZOmega) :
    finSum n (fun i => if i = i₀ then f i else 0) = f i₀ := by
  induction n with
  | zero => exact Fin.elim0 i₀
  | succ n ih =>
    simp only [finSum]
    by_cases hlast : Fin.last n = i₀
    · have hprev : finSum n (fun i => if i.castSucc = i₀ then f i.castSucc else 0) = 0 := by
        calc
          finSum n (fun i => if i.castSucc = i₀ then f i.castSucc else 0)
              = finSum n (fun _ => 0) := by
                apply finSum_congr; intro i
                have hne : i.castSucc ≠ i₀ := by rw [← hlast]; exact Fin.ne_of_lt i.is_lt
                simp [hne]
          _ = 0 := finSum_zero n
      rw [hprev, ZOmega.zero_add]; simp [hlast]
    · have hlt : i₀.val < n := by
        have h1 := i₀.is_lt
        have h2 : i₀.val ≠ n := fun hv => hlast (Fin.ext hv.symm)
        omega
      let j₀ : Fin n := ⟨i₀.val, hlt⟩
      have hcast : j₀.castSucc = i₀ := Fin.ext rfl
      have hprev : finSum n (fun i => if i.castSucc = i₀ then f i.castSucc else 0) = f j₀.castSucc := by
        have hih := ih j₀ (fun i => f i.castSucc)
        rw [← hih]
        apply finSum_congr; intro i
        by_cases hij : i = j₀
        · subst hij; simp [hcast]
        · have hne : i.castSucc ≠ i₀ := fun heq => hij (Fin.ext (by
            have hv : i.castSucc.val = i₀.val := congrArg Fin.val heq
            exact hv))
          simp [hij, hne]
      rw [hprev, hcast]; simp [hlast]

private theorem finSum_prod_split {m n : Nat} (f : Fin (m * n) → ZOmega) :
    finSum (m * n) f =
    finSum m (fun a => finSum n (fun b => f (packFin a b))) := by
  induction m with
  | zero =>
    rw [finSum_cast (Nat.zero_mul n)]
    rfl
  | succ m ih =>
    have hmul : (m + 1) * n = m * n + n := by rw [Nat.add_mul, Nat.one_mul]
    rw [finSum_cast hmul, finSum_add_split]
    simp only [finSum]
    rw [ih (fun k => f ⟨k.val, hmul ▸ (by omega : k.val < m * n + n)⟩)]
    rfl

/-- Exact trace-adjoint identity `Tr(L_E(W) X) = Tr(W Tr_{E2}(X)) + Tr(W Tr_{E1}(X))`. -/
theorem trace_liftLE_eq {dA dE : Nat} (hE : 0 < dE)
    (W : Mat (dA * dE) (dA * dE)) (X : Mat (dA * dE * dE) (dA * dE * dE)) :
    matTrace (matMul (liftLE W) X) =
    matTrace (matMul W (ptraceE2 X)) + matTrace (matMul W (ptraceE1 X)) := by
  unfold matTrace matMul
  have hL : ∀ r c, liftLE W r c * X c r =
      (if r.val % dE = c.val % dE then
        W ⟨r.val / dE, div_lt_of_lt_mul_right r.is_lt⟩
          ⟨c.val / dE, div_lt_of_lt_mul_right c.is_lt⟩ * X c r
       else 0) +
      (if (r.val / dE) % dE = (c.val / dE) % dE then
        W (packFin ⟨(r.val / dE) / dE, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right r.is_lt)⟩
                   ⟨r.val % dE, Nat.mod_lt _ hE⟩)
          (packFin ⟨(c.val / dE) / dE, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right c.is_lt)⟩
                   ⟨c.val % dE, Nat.mod_lt _ hE⟩) * X c r
       else 0) := by
    intro r c
    unfold liftLE
    simp only [hE, dite_true]
    rw [ZOmega.right_distrib]
    congr 1
    · split <;> simp
    · split <;> simp [packFin]
  rw [finSum_congr (fun r => finSum_congr (fun c => hL r c))]
  rw [finSum_congr (fun r => finSum_add _ _), finSum_add]
  congr 1
  · -- Term 1: equals Tr(W * ptraceE2 X)
    rw [finSum_prod_split]
    apply finSum_congr; intro ae1
    have hinner : ∀ (e2 : Fin dE),
        finSum (dA * dE * dE) (fun c =>
          if (packFin ae1 e2).val % dE = c.val % dE then
            W ⟨(packFin ae1 e2).val / dE, div_lt_of_lt_mul_right (packFin ae1 e2).is_lt⟩
              ⟨c.val / dE, div_lt_of_lt_mul_right c.is_lt⟩ *
            X c (packFin ae1 e2)
          else 0) =
        finSum (dA * dE) (fun ae1p => W ae1 ae1p * X (packFin ae1p e2) (packFin ae1 e2)) := by
      intro e2
      rw [finSum_prod_split]
      apply finSum_congr; intro ae1p
      have hsel :
          finSum dE (fun e2p =>
            if (packFin ae1 e2).val % dE = (packFin ae1p e2p).val % dE then
              W ⟨(packFin ae1 e2).val / dE, div_lt_of_lt_mul_right (packFin ae1 e2).is_lt⟩
                ⟨(packFin ae1p e2p).val / dE, div_lt_of_lt_mul_right (packFin ae1p e2p).is_lt⟩ *
              X (packFin ae1p e2p) (packFin ae1 e2)
            else 0) =
          finSum dE (fun e2p => if e2p = e2 then
            W ae1 ae1p * X (packFin ae1p e2p) (packFin ae1 e2)
          else 0) := by
        apply finSum_congr; intro e2p
        have hm1 : (packFin ae1 e2).val % dE = e2.val := mod_mul_add_right e2.is_lt
        have hm2 : (packFin ae1p e2p).val % dE = e2p.val := mod_mul_add_right e2p.is_lt
        simp only [hm1, hm2]
        by_cases h : e2p = e2
        · subst h
          simp only [ite_true]
          congr 1
          congr 1
          · apply Fin.ext; dsimp [packFin]; exact div_mul_add_right hE e2p.is_lt
          · apply Fin.ext; dsimp [packFin]; exact div_mul_add_right hE e2p.is_lt
        · have hne : e2.val ≠ e2p.val := fun hv => h (Fin.ext hv.symm)
          simp [h, hne]
      rw [hsel, finSum_ite_eq_z]
    rw [finSum_congr hinner, finSum_swap]
    apply finSum_congr; intro ae1p
    unfold ptraceE2
    simp only [hE, dite_true]
    rw [finSum_mul_left]
    rfl
  · -- Term 2: equals Tr(W * ptraceE1 X)
    rw [finSum_prod_split]
    rw [finSum_prod_split (fun ae1 => _)]
    have hsw_out : ∀ a : Fin dA,
        finSum dE (fun e1 => finSum dE (fun e2 =>
          finSum (dA * dE * dE) (fun c =>
            if ((packFin (packFin a e1) e2).val / dE) % dE = (c.val / dE) % dE then
              W (packFin ⟨((packFin (packFin a e1) e2).val / dE) / dE,
                          div_lt_of_lt_mul_right (div_lt_of_lt_mul_right (packFin (packFin a e1) e2).is_lt)⟩
                         ⟨(packFin (packFin a e1) e2).val % dE, Nat.mod_lt _ hE⟩)
                (packFin ⟨(c.val / dE) / dE, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right c.is_lt)⟩
                         ⟨c.val % dE, Nat.mod_lt _ hE⟩) *
              X c (packFin (packFin a e1) e2)
            else 0))) =
        finSum dE (fun e2 => finSum dA (fun ap => finSum dE (fun e2p =>
          W (packFin a e2) (packFin ap e2p) * ptraceE1 X (packFin ap e2p) (packFin a e2)))) := by
      intro a
      rw [finSum_swap]
      apply finSum_congr; intro e2
      have hcol : ∀ e1 : Fin dE,
          finSum (dA * dE * dE) (fun c =>
            if ((packFin (packFin a e1) e2).val / dE) % dE = (c.val / dE) % dE then
              W (packFin ⟨((packFin (packFin a e1) e2).val / dE) / dE,
                          div_lt_of_lt_mul_right (div_lt_of_lt_mul_right (packFin (packFin a e1) e2).is_lt)⟩
                         ⟨(packFin (packFin a e1) e2).val % dE, Nat.mod_lt _ hE⟩)
                (packFin ⟨(c.val / dE) / dE, div_lt_of_lt_mul_right (div_lt_of_lt_mul_right c.is_lt)⟩
                         ⟨c.val % dE, Nat.mod_lt _ hE⟩) *
              X c (packFin (packFin a e1) e2)
            else 0) =
          finSum dA (fun ap => finSum dE (fun e2p =>
            W (packFin a e2) (packFin ap e2p) *
            X (packFin (packFin ap e1) e2p) (packFin (packFin a e1) e2))) := by
        intro e1
        rw [finSum_prod_split]
        rw [finSum_prod_split (fun ae1p => _)]
        apply finSum_congr; intro ap
        rw [finSum_swap]
        apply finSum_congr; intro e2p
        have hsel2 :
            finSum dE (fun e1p =>
              if ((packFin (packFin a e1) e2).val / dE) % dE =
                 ((packFin (packFin ap e1p) e2p).val / dE) % dE then
                W (packFin ⟨((packFin (packFin a e1) e2).val / dE) / dE,
                            div_lt_of_lt_mul_right (div_lt_of_lt_mul_right (packFin (packFin a e1) e2).is_lt)⟩
                           ⟨(packFin (packFin a e1) e2).val % dE, Nat.mod_lt _ hE⟩)
                  (packFin ⟨((packFin (packFin ap e1p) e2p).val / dE) / dE,
                            div_lt_of_lt_mul_right (div_lt_of_lt_mul_right (packFin (packFin ap e1p) e2p).is_lt)⟩
                           ⟨(packFin (packFin ap e1p) e2p).val % dE, Nat.mod_lt _ hE⟩) *
                X (packFin (packFin ap e1p) e2p) (packFin (packFin a e1) e2)
              else 0) =
            finSum dE (fun e1p => if e1p = e1 then
              W (packFin a e2) (packFin ap e2p) *
              X (packFin (packFin ap e1p) e2p) (packFin (packFin a e1) e2)
            else 0) := by
          apply finSum_congr; intro e1p
          have hd1 : (packFin (packFin a e1) e2).val / dE = a.val * dE + e1.val :=
            div_mul_add_right hE e2.is_lt
          have hd2 : (packFin (packFin ap e1p) e2p).val / dE = ap.val * dE + e1p.val :=
            div_mul_add_right hE e2p.is_lt
          have hm1 : (a.val * dE + e1.val) % dE = e1.val := mod_mul_add_right e1.is_lt
          have hm2 : (ap.val * dE + e1p.val) % dE = e1p.val := mod_mul_add_right e1p.is_lt
          simp only [hd1, hd2, hm1, hm2]
          by_cases h : e1p = e1
          · subst h
            simp only [ite_true]
            congr 1
            congr 1
            · apply Fin.ext; dsimp [packFin]
              rw [div_mul_add_right hE e1p.is_lt, mod_mul_add_right e2.is_lt]
            · apply Fin.ext; dsimp [packFin]
              rw [div_mul_add_right hE e1p.is_lt, mod_mul_add_right e2p.is_lt]
          · have hne : e1.val ≠ e1p.val := fun hv => h (Fin.ext hv.symm)
            simp [h, hne]
        rw [hsel2, finSum_ite_eq_z]
      rw [finSum_congr hcol, finSum_swap]
      apply finSum_congr; intro ap
      rw [finSum_swap]
      apply finSum_congr; intro e2p
      unfold ptraceE1
      simp only [hE, dite_true]
      rw [finSum_mul_left]
      apply finSum_congr; intro e1
      congr 1; congr 1
      · apply Fin.ext; dsimp [packFin]
        rw [div_mul_add_right hE e2p.is_lt, mod_mul_add_right e2p.is_lt]
      · apply Fin.ext; dsimp [packFin]
        rw [div_mul_add_right hE e2.is_lt, mod_mul_add_right e2.is_lt]
    rw [finSum_congr hsw_out]
    symm
    rw [finSum_prod_split]
    apply finSum_congr; intro a
    apply finSum_congr; intro e2
    rw [finSum_prod_split]

/--
  Theorem L5 (Direct Dual 2-Extendibility Soundness):
  If `Q • liftLE W` (with `Q > 0`) is Gram-PSD and `re2(Tr(W J)) < 0`,
  then `J` admits NO Gram-PSD symmetric 2-extension `X` with `Tr_{E2}(X) = J` and `Tr_{E1}(X) = J`!
-/
theorem not_two_extendible_direct {dA dE : Nat} (hE : 0 < dE) {Q : Int} (hQ : 0 < Q)
    (W J : Mat (dA * dE) (dA * dE))
    (hLW_psd : IsGramPSD (matSmul Q (liftLE W)))
    (hneg : ZOmega.re2 (matTrace (matMul W J)) < 0) :
    ¬ ∃ (X : Mat (dA * dE * dE) (dA * dE * dE)),
        IsGramPSD X ∧
        (∀ r c, ptraceE2 X r c = J r c) ∧
        (∀ r c, ptraceE1 X r c = J r c) := by
  rintro ⟨X, hX_psd, hE2, hE1⟩
  have htr : matTrace (matMul (liftLE W) X) =
      matTrace (matMul W J) + matTrace (matMul W J) := by
    rw [trace_liftLE_eq hE W X]
    congr 1
    · unfold matTrace matMul
      apply finSum_congr; intro i; apply finSum_congr; intro j; rw [hE2 j i]
    · unfold matTrace matMul
      apply finSum_congr; intro i; apply finSum_congr; intro j; rw [hE1 j i]
  exact not_two_extendible_of_witness hQ W J (liftLE W) hLW_psd hneg ⟨X, hX_psd, htr⟩

/--
  Theorem L8 (Proportional-Ray d_E = 2 Exact Decomposability Identity):
  For any dimension `d`, any integer ratio `t`, and any (possibly non-normal) matrix `B : Mat d d`,
  let `W = block2 (t • I) B B^dag I`, `P = block2 (B B^dag) B B^dag I`,
  `Q = block2 (B^dag B) B^dag B I`, and `R = block2 (t*(t+1) • I - t • B B^dag - B^dag B) 0 0 0`.
  Then `(t + 1) • W = t • P + ptQubit Q + R` identically entrywise!
  When `t > 0` and `M(W) >= 0`, `t • B B^dag + B^dag B <= t*(t+1) • I`, so `R >= 0`
  and `W` is explicitly decomposable (`P, Q, R >= 0`).
-/
theorem proportional_dE2_decomposable_identity {d : Nat} (t : Int) (B : Mat d d) :
    let I := matId d
    let BBd := matMul B (matDag B)
    let BdB := matMul (matDag B) B
    let W := block2 (matSmul t I) B (matDag B) I
    let P := block2 BBd B (matDag B) I
    let Q := block2 BdB (matDag B) B I
    let R := block2 (fun i j => ZOmega.smul (t * (t + 1)) (I i j) - ZOmega.smul t (BBd i j) - BdB i j)
                    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    ∀ r c, matSmul (t + 1) W r c = matAdd (matAdd (matSmul t P) (ptQubit Q)) R r c := by
  intro I BBd BdB W P Q R r c
  dsimp only [W, P, Q, R, matSmul, matAdd]
  rw [ptQubit_block2]
  dsimp only [block2]
  have hr2 : r.val % 2 = 0 ∨ r.val % 2 = 1 := by omega
  have hc2 : c.val % 2 = 0 ∨ c.val % 2 = 1 := by omega
  rcases hr2 with hr0 | hr1 <;> rcases hc2 with hc0 | hc1
  · simp only [hr0, hc0, matSmul]
    cases I ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ia ib =>
    cases BBd ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk xa xb =>
    cases BdB ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ya yb =>
    apply ZOmega.ext <;> simp [ZOmega.smul]
    · have h1 : (t + 1) * (t * ia) = t * (t + 1) * ia := by ac_rfl
      omega
    · have h1 : (t + 1) * (t * ib) = t * (t + 1) * ib := by ac_rfl
      omega
  · simp only [hr0, hc1]
    cases B ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ba bb =>
    apply ZOmega.ext <;> simp [ZOmega.smul]
    · rw [Int.add_mul, Int.one_mul]
    · rw [Int.add_mul, Int.one_mul]
  · simp only [hr1, hc0]
    cases matDag B ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ba bb =>
    apply ZOmega.ext <;> simp [ZOmega.smul]
    · rw [Int.add_mul, Int.one_mul]
    · rw [Int.add_mul, Int.one_mul]
  · simp only [hr1, hc1]
    cases I ⟨r.val / 2, _⟩ ⟨c.val / 2, _⟩ with | mk ia ib =>
    apply ZOmega.ext <;> simp [ZOmega.smul]
    · rw [Int.add_mul, Int.one_mul]
    · rw [Int.add_mul, Int.one_mul]

/--
  Theorem L9 (Lemma 4.2 Case 3 Exact Minor Contradiction over Int):
  If `(c2, s2, c4, s4)` are nonzero and `(g11, g22, g12, g21, g13, g23)` satisfy the four
  5-cycle G-orthogonality equations of Lemma 4.2 Case 3, then the cleared product identity
  `(s2*c4*s4) * (s2*c2*s4) * (g12 * g21) = (c2*c4) * (c2^2 + s2^2) * (c4^2 + s4^2) * (g11 * g22)`
  holds, and when `g11 > 0`, `g22 > 0`, we have `g11 * g22 < g12 * g21` (strictly negative 2x2 minor).
-/
theorem upb_case3_minor_contradiction
    (c2 s2 c4 s4 g11 g22 g12 g21 g13 g23 : Int)
    (hc2 : c2 ≠ 0) (hs2 : s2 ≠ 0) (hc4 : c4 ≠ 0) (hs4 : s4 ≠ 0)
    (hg11 : 0 < g11) (hg22 : 0 < g22)
    (h0 : c2 * g11 + s2 * g13 = 0)
    (h1 : c4 * g22 + s4 * g23 = 0)
    (h2 : -s2 * c4 * g21 - c2 * s4 * g22 + c2 * c4 * g23 = 0)
    (h3 : -s2 * c4 * g11 - c2 * s4 * g12 + c2 * c4 * g13 = 0) :
    g11 * g22 < g12 * g21 := by
  have eq21 : s2 * c4 * s4 * g21 = -(c2 * (c4 * c4 + s4 * s4) * g22) := by
    have ha : s4 * (-s2 * c4 * g21 - c2 * s4 * g22 + c2 * c4 * g23) = 0 := by rw [h2]; simp
    have hb : s4 * g23 = -(c4 * g22) := by omega
    have hmul : s4 * (c2 * c4 * g23) = c2 * c4 * (s4 * g23) := by
      rw [← Int.mul_assoc, Int.mul_comm s4 (c2 * c4), Int.mul_assoc]
    have hmul2 : s4 * (-s2 * c4 * g21) = -(s2 * c4 * s4 * g21) := by
      have t1 : -s2 * c4 * g21 = -(s2 * c4 * g21) := by simp [Int.neg_mul]
      rw [t1, Int.mul_neg]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm s4 (s2 * c4), Int.mul_assoc]
    have hmul3 : s4 * (c2 * s4 * g22) = c2 * (s4 * s4) * g22 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm s4 c2, Int.mul_assoc c2 s4 s4]
    have hmul4 : c2 * c4 * (-(c4 * g22)) = -(c2 * (c4 * c4) * g22) := by
      rw [Int.mul_neg]
      congr 1
      rw [← Int.mul_assoc, Int.mul_assoc c2 c4 c4]
    rw [Int.mul_add, Int.mul_sub, hmul, hb, hmul2, hmul3, hmul4] at ha
    have hdist : c2 * (c4 * c4 + s4 * s4) * g22 = c2 * (c4 * c4) * g22 + c2 * (s4 * s4) * g22 := by
      rw [Int.mul_add, Int.add_mul]
    omega
  have eq12 : c2 * s2 * s4 * g12 = -(c4 * (c2 * c2 + s2 * s2) * g11) := by
    have ha : s2 * (-s2 * c4 * g11 - c2 * s4 * g12 + c2 * c4 * g13) = 0 := by rw [h3]; simp
    have hb : s2 * g13 = -(c2 * g11) := by omega
    have hmul : s2 * (c2 * c4 * g13) = c2 * c4 * (s2 * g13) := by
      rw [← Int.mul_assoc, Int.mul_comm s2 (c2 * c4), Int.mul_assoc]
    have hmul2 : s2 * (-s2 * c4 * g11) = -(c4 * (s2 * s2) * g11) := by
      have t1 : -s2 * c4 * g11 = -(s2 * c4 * g11) := by simp [Int.neg_mul]
      rw [t1, Int.mul_neg]
      congr 1
      ac_rfl
    have hmul3 : s2 * (c2 * s4 * g12) = c2 * s2 * s4 * g12 := by
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm s2 c2]
    have hmul4 : c2 * c4 * (-(c2 * g11)) = -(c4 * (c2 * c2) * g11) := by
      rw [Int.mul_neg]
      congr 1
      rw [← Int.mul_assoc, Int.mul_comm c2 c4, Int.mul_assoc c4 c2 c2]
    rw [Int.mul_add, Int.mul_sub, hmul, hb, hmul2, hmul3, hmul4] at ha
    have hdist : c4 * (c2 * c2 + s2 * s2) * g11 = c4 * (c2 * c2) * g11 + c4 * (s2 * s2) * g11 := by
      rw [Int.mul_add, Int.add_mul]
    omega
  have hprod : (c2 * c4) * (s2 * s2 * s4 * s4 * (g12 * g21)) =
               (c2 * c4) * ((c2 * c2 + s2 * s2) * (c4 * c4 + s4 * s4) * (g11 * g22)) := by
    have lhs_eq : (c2 * s2 * s4 * g12) * (s2 * c4 * s4 * g21) =
                  (c2 * c4) * (s2 * s2 * s4 * s4 * (g12 * g21)) := by
      ac_rfl
    have rhs_eq : (-(c4 * (c2 * c2 + s2 * s2) * g11)) * (-(c2 * (c4 * c4 + s4 * s4) * g22)) =
                  (c2 * c4) * ((c2 * c2 + s2 * s2) * (c4 * c4 + s4 * s4) * (g11 * g22)) := by
      rw [Int.neg_mul_neg]
      ac_rfl
    rw [← lhs_eq, eq12, eq21, rhs_eq]
  have hc2c4 : c2 * c4 ≠ 0 := Int.mul_ne_zero hc2 hc4
  have hcancel : s2 * s2 * s4 * s4 * (g12 * g21) =
                 (c2 * c2 + s2 * s2) * (c4 * c4 + s4 * s4) * (g11 * g22) :=
    Int.eq_of_mul_eq_mul_left hc2c4 hprod
  have hsq : ∀ x : Int, x ≠ 0 → 0 < x * x := by
    intro x hx
    rcases Int.lt_trichotomy x 0 with hlt | rfl | hgt
    · exact Int.mul_pos_of_neg_of_neg hlt hlt
    · exact absurd rfl hx
    · exact Int.mul_pos hgt hgt
  have hc2_pos : 0 < c2 * c2 := hsq c2 hc2
  have hs2_pos : 0 < s2 * s2 := hsq s2 hs2
  have hc4_pos : 0 < c4 * c4 := hsq c4 hc4
  have hs4_pos : 0 < s4 * s4 := hsq s4 hs4
  have hg_pos : 0 < g11 * g22 := Int.mul_pos hg11 hg22
  have hfac_lt : s2 * s2 * (s4 * s4) < (c2 * c2 + s2 * s2) * (c4 * c4 + s4 * s4) := by
    have h1 : s2 * s2 < c2 * c2 + s2 * s2 := by omega
    have h2 : s4 * s4 < c4 * c4 + s4 * s4 := by omega
    have hstep1 : s2 * s2 * (s4 * s4) < (c2 * c2 + s2 * s2) * (s4 * s4) :=
      Int.mul_lt_mul_of_pos_right h1 hs4_pos
    have hstep2 : (c2 * c2 + s2 * s2) * (s4 * s4) < (c2 * c2 + s2 * s2) * (c4 * c4 + s4 * s4) :=
      Int.mul_lt_mul_of_pos_left h2 (by omega)
    exact Int.lt_trans hstep1 hstep2
  have hstrict : s2 * s2 * s4 * s4 * (g11 * g22) < s2 * s2 * s4 * s4 * (g12 * g21) := by
    rw [hcancel]
    have hre : s2 * s2 * s4 * s4 = s2 * s2 * (s4 * s4) := by ac_rfl
    rw [hre]
    exact Int.mul_lt_mul_of_pos_right hfac_lt hg_pos
  have hss_pos : 0 < s2 * s2 * s4 * s4 := by
    have hre : s2 * s2 * s4 * s4 = (s2 * s2) * (s4 * s4) := by ac_rfl
    rw [hre]
    exact Int.mul_pos hs2_pos hs4_pos
  exact Int.lt_of_mul_lt_mul_left hstrict (Int.le_of_lt hss_pos)

end MinimalTransposeDeg


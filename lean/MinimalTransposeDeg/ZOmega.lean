/-
  Exact Eisenstein integer ring Z[omega], where omega^2 + omega + 1 = 0.
  Pure Init (zero external dependencies, zero floats, zero native_decide).
-/

namespace MinimalTransposeDeg

/-- Element `a + b * omega` of the Eisenstein integer ring `Z[omega]`. -/
structure ZOmega where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZOmega

def zero : ZOmega := ⟨0, 0⟩
def one : ZOmega := ⟨1, 0⟩
def omega : ZOmega := ⟨0, 1⟩
def omega2 : ZOmega := ⟨-1, -1⟩

def ofInt (n : Int) : ZOmega := ⟨n, 0⟩

def add (x y : ZOmega) : ZOmega := ⟨x.a + y.a, x.b + y.b⟩
def neg (x : ZOmega) : ZOmega := ⟨-x.a, -x.b⟩
def sub (x y : ZOmega) : ZOmega := ⟨x.a - y.a, x.b - y.b⟩

/-- Multiplication using `omega^2 = -1 - omega`. -/
def mul (x y : ZOmega) : ZOmega :=
  ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩

/-- Complex conjugation: `conj(a + b*omega) = (a - b) - b*omega`. -/
def conj (x : ZOmega) : ZOmega := ⟨x.a - x.b, -x.b⟩

/-- Integer scalar multiplication. -/
def smul (k : Int) (x : ZOmega) : ZOmega := ⟨k * x.a, k * x.b⟩

/-- Twice the real part: `2 * Re(a + b*omega) = 2*a - b`. -/
def re2 (x : ZOmega) : Int := 2 * x.a - x.b

/-- Exact squared modulus: `|a + b*omega|^2 = a^2 - a*b + b^2`. -/
def norm2 (x : ZOmega) : Int := x.a * x.a - x.a * x.b + x.b * x.b

/-- L1 majorant `|a| + |b| >= |a + b*omega|`. -/
def l1Bound (x : ZOmega) : Int := (x.a.natAbs : Int) + (x.b.natAbs : Int)

instance : Add ZOmega := ⟨add⟩
instance : Neg ZOmega := ⟨neg⟩
instance : Sub ZOmega := ⟨sub⟩
instance : Mul ZOmega := ⟨mul⟩
instance : Zero ZOmega := ⟨zero⟩
instance : One ZOmega := ⟨one⟩

@[simp] theorem add_def (x y : ZOmega) : x + y = ⟨x.a + y.a, x.b + y.b⟩ := rfl
@[simp] theorem sub_def (x y : ZOmega) : x - y = ⟨x.a - y.a, x.b - y.b⟩ := rfl
@[simp] theorem neg_def (x : ZOmega) : -x = ⟨-x.a, -x.b⟩ := rfl
@[simp] theorem mul_def (x y : ZOmega) :
    x * y = ⟨x.a * y.a - x.b * y.b, x.a * y.b + x.b * y.a - x.b * y.b⟩ := rfl
@[simp] theorem zero_def : (0 : ZOmega) = ⟨0, 0⟩ := rfl
@[simp] theorem one_def : (1 : ZOmega) = ⟨1, 0⟩ := rfl

theorem ext {x y : ZOmega} (ha : x.a = y.a) (hb : x.b = y.b) : x = y := by
  cases x; cases y; simp_all

theorem add_zero (x : ZOmega) : x + 0 = x := by
  cases x; apply ext <;> simp

theorem zero_add (x : ZOmega) : 0 + x = x := by
  cases x; apply ext <;> simp

theorem add_comm (x y : ZOmega) : x + y = y + x := by
  cases x; cases y; apply ext <;> simp <;> omega

theorem add_assoc (x y z : ZOmega) : (x + y) + z = x + (y + z) := by
  cases x; cases y; cases z; apply ext <;> simp <;> omega

theorem mul_zero (x : ZOmega) : x * 0 = 0 := by
  cases x; apply ext <;> simp

theorem zero_mul (x : ZOmega) : 0 * x = 0 := by
  cases x; apply ext <;> simp

theorem mul_one (x : ZOmega) : x * 1 = x := by
  cases x; apply ext <;> simp

theorem one_mul (x : ZOmega) : 1 * x = x := by
  cases x; apply ext <;> simp

theorem mul_comm (x y : ZOmega) : x * y = y * x := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  apply ext
  · simp [Int.mul_comm]
  · simp [Int.mul_comm]; omega

theorem left_distrib (x y z : ZOmega) : x * (y + z) = x * y + x * z := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  apply ext
  · simp only [add_def, mul_def]
    rw [Int.mul_add, Int.mul_add]
    omega
  · simp only [add_def, mul_def]
    rw [Int.mul_add, Int.mul_add, Int.mul_add]
    omega

theorem right_distrib (x y z : ZOmega) : (x + y) * z = x * z + y * z := by
  rw [mul_comm, left_distrib, mul_comm, mul_comm z y]

theorem mul_assoc (x y z : ZOmega) : (x * y) * z = x * (y * z) := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  cases z with | mk za zb =>
  apply ext
  · simp only [mul_def]
    have h1 : (xa * ya - xb * yb) * za = xa * (ya * za) - xb * (yb * za) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h2 : (xa * yb + xb * ya - xb * yb) * zb =
        xa * (yb * zb) + xb * (ya * zb) - xb * (yb * zb) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h3 : xa * (ya * za - yb * zb) = xa * (ya * za) - xa * (yb * zb) := Int.mul_sub _ _ _
    have h4 : xb * (ya * zb + yb * za - yb * zb) =
        xb * (ya * zb) + xb * (yb * za) - xb * (yb * zb) := by
      rw [Int.mul_sub, Int.mul_add]
    omega
  · simp only [mul_def]
    have h1 : (xa * ya - xb * yb) * zb = xa * (ya * zb) - xb * (yb * zb) := by
      rw [Int.sub_mul, Int.mul_assoc, Int.mul_assoc]
    have h2 : (xa * yb + xb * ya - xb * yb) * za =
        xa * (yb * za) + xb * (ya * za) - xb * (yb * za) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h3 : (xa * yb + xb * ya - xb * yb) * zb =
        xa * (yb * zb) + xb * (ya * zb) - xb * (yb * zb) := by
      rw [Int.sub_mul, Int.add_mul, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
    have h4 : xa * (ya * zb + yb * za - yb * zb) =
        xa * (ya * zb) + xa * (yb * za) - xa * (yb * zb) := by
      rw [Int.mul_sub, Int.mul_add]
    have h5 : xb * (ya * za - yb * zb) = xb * (ya * za) - xb * (yb * zb) := Int.mul_sub _ _ _
    have h6 : xb * (ya * zb + yb * za - yb * zb) =
        xb * (ya * zb) + xb * (yb * za) - xb * (yb * zb) := by
      rw [Int.mul_sub, Int.mul_add]
    omega

theorem conj_zero : conj 0 = 0 := rfl

theorem conj_add (x y : ZOmega) : conj (x + y) = conj x + conj y := by
  cases x; cases y; apply ext <;> simp [conj] <;> omega

theorem conj_conj (x : ZOmega) : conj (conj x) = x := by
  cases x; apply ext <;> simp [conj] <;> omega

theorem conj_mul (x y : ZOmega) : conj (x * y) = conj x * conj y := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  apply ext
  · simp only [conj, mul_def]
    have h1 : (xa - xb) * (ya - yb) = xa * ya - xa * yb - xb * ya + xb * yb := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have h2 : (-xb) * (-yb) = xb * yb := Int.neg_mul_neg xb yb
    omega
  · simp only [conj, mul_def]
    have h1 : (xa - xb) * (-yb) = -(xa * yb) + xb * yb := by
      rw [Int.mul_neg, Int.sub_mul]; omega
    have h2 : (-xb) * (ya - yb) = -(xb * ya) + xb * yb := by
      rw [Int.neg_mul, Int.mul_sub]; omega
    have h3 : (-xb) * (-yb) = xb * yb := Int.neg_mul_neg xb yb
    omega

theorem conj_smul (k : Int) (x : ZOmega) : conj (smul k x) = smul k (conj x) := by
  cases x with | mk xa xb =>
  apply ext
  · simp only [conj, smul]; rw [Int.mul_sub]
  · simp only [conj, smul]; rw [Int.mul_neg]

theorem smul_add (k : Int) (x y : ZOmega) : smul k (x + y) = smul k x + smul k y := by
  cases x; cases y; apply ext <;> simp [smul, Int.mul_add]

theorem smul_mul_left (k : Int) (x y : ZOmega) : smul k (x * y) = smul k x * y := by
  cases x with | mk xa xb =>
  cases y with | mk ya yb =>
  apply ext
  · simp only [smul, mul_def]
    rw [Int.mul_sub, Int.mul_assoc, Int.mul_assoc]
  · simp only [smul, mul_def]
    rw [Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]

theorem smul_mul_right (k : Int) (x y : ZOmega) : smul k (x * y) = x * smul k y := by
  rw [mul_comm, smul_mul_left, mul_comm]

theorem re2_zero : re2 0 = 0 := rfl

theorem re2_add (x y : ZOmega) : re2 (x + y) = re2 x + re2 y := by
  cases x; cases y; simp [re2]; omega

theorem re2_conj (x : ZOmega) : re2 (conj x) = re2 x := by
  cases x; simp [re2, conj]; omega

theorem re2_smul (k : Int) (x : ZOmega) : re2 (smul k x) = k * re2 x := by
  cases x with | mk xa xb =>
  simp only [re2, smul]
  rw [Int.mul_sub]
  have hc : 2 * (k * xa) = k * (2 * xa) := by
    rw [← Int.mul_assoc, Int.mul_comm 2 k, Int.mul_assoc]
  omega

theorem mul_conj_eq (x : ZOmega) : x * conj x = ⟨x.norm2, 0⟩ := by
  cases x with | mk xa xb =>
  apply ext
  · simp only [mul_def, conj, norm2]
    have h1 : xa * (xa - xb) = xa * xa - xa * xb := Int.mul_sub _ _ _
    have h2 : xb * (-xb) = -(xb * xb) := Int.mul_neg _ _
    omega
  · simp only [mul_def, conj]
    have h1 : xa * (-xb) = -(xa * xb) := Int.mul_neg _ _
    have h2 : xb * (xa - xb) = xb * xa - xb * xb := Int.mul_sub _ _ _
    have h3 : xb * (-xb) = -(xb * xb) := Int.mul_neg _ _
    have h4 : xb * xa = xa * xb := Int.mul_comm xb xa
    omega

theorem conj_mul_self_re2 (x : ZOmega) : re2 (conj x * x) = 2 * x.norm2 := by
  rw [mul_comm, mul_conj_eq]
  simp [re2]

private theorem int_sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have h2 : (-a) * (-a) = a * a := Int.neg_mul_neg a a
    rw [← h2]
    exact Int.mul_nonneg hneg hneg

theorem norm2_nonneg (x : ZOmega) : 0 ≤ x.norm2 := by
  cases x with | mk xa xb =>
  simp only [norm2]
  have hsq1 : 0 ≤ (2 * xa - xb) * (2 * xa - xb) := int_sq_nonneg _
  have hsq2 : 0 ≤ xb * xb := int_sq_nonneg _
  have hid : (2 * xa - xb) * (2 * xa - xb) + 3 * (xb * xb) =
      4 * (xa * xa - xa * xb + xb * xb) := by
    have e1 : (2 * xa - xb) * (2 * xa - xb) =
        4 * (xa * xa) - 4 * (xa * xb) + xb * xb := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      have c1 : (2 * xa) * (2 * xa) = 4 * (xa * xa) := by
        rw [Int.mul_assoc, ← Int.mul_assoc xa 2 xa, Int.mul_comm xa 2, Int.mul_assoc]; omega
      have c2 : (2 * xa) * xb = 2 * (xa * xb) := Int.mul_assoc _ _ _
      have c3 : xb * (2 * xa) = 2 * (xa * xb) := by
        rw [Int.mul_comm, Int.mul_assoc]
      omega
    omega
  omega

theorem norm2_mul (x y : ZOmega) : (x * y).norm2 = x.norm2 * y.norm2 := by
  have h1 : (x * y) * conj (x * y) = ⟨(x * y).norm2, 0⟩ := mul_conj_eq (x * y)
  have h2 : (x * y) * conj (x * y) = (x * conj x) * (y * conj y) := by
    rw [conj_mul]
    rw [mul_assoc, ← mul_assoc y, mul_comm y (conj x), mul_assoc (conj x), ← mul_assoc]
  have h3 : (⟨(x * y).norm2, 0⟩ : ZOmega) = ⟨x.norm2, 0⟩ * ⟨y.norm2, 0⟩ := by
    rw [← h1, h2, mul_conj_eq, mul_conj_eq]
  have h4 : (⟨x.norm2, 0⟩ : ZOmega) * ⟨y.norm2, 0⟩ = ⟨x.norm2 * y.norm2, 0⟩ := by
    apply ext <;> simp
  rw [h4] at h3
  injection h3

theorem norm2_conj (x : ZOmega) : (conj x).norm2 = x.norm2 := by
  have h := mul_conj_eq (conj x)
  rw [conj_conj, mul_comm, mul_conj_eq] at h
  injection h with ha
  exact ha.symm

theorem re2_sq_le_4_norm2 (x : ZOmega) : x.re2 * x.re2 ≤ 4 * x.norm2 := by
  cases x with | mk xa xb =>
  simp only [re2, norm2]
  have hsq : 0 ≤ xb * xb := int_sq_nonneg xb
  have hid : (2 * xa - xb) * (2 * xa - xb) + 3 * (xb * xb) =
      4 * (xa * xa - xa * xb + xb * xb) := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have c1 : (2 * xa) * (2 * xa) = 4 * (xa * xa) := by
      rw [Int.mul_assoc, ← Int.mul_assoc xa 2 xa, Int.mul_comm xa 2, Int.mul_assoc]; omega
    have c2 : (2 * xa) * xb = 2 * (xa * xb) := Int.mul_assoc _ _ _
    have c3 : xb * (2 * xa) = 2 * (xa * xb) := by rw [Int.mul_comm, Int.mul_assoc]
    omega
  omega

private theorem natAbs_mul_self (a : Int) : (a.natAbs : Int) * (a.natAbs : Int) = a * a := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have h : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    rw [h, Int.neg_mul_neg]

private theorem neg_natAbs_le_self (a : Int) : -(a.natAbs : Int) ≤ a := by
  cases a with
  | ofNat n => simp
  | negSucc n =>
    simp only [Int.natAbs_negSucc]
    have h : Int.negSucc n = -((n + 1 : Nat) : Int) := rfl
    omega

private theorem neg_le_of_natAbs_le (a b : Int) :
    -((a.natAbs : Int) * (b.natAbs : Int)) ≤ a * b := by
  have h1 : ((a * b).natAbs : Int) = (a.natAbs : Int) * (b.natAbs : Int) := by
    rw [Int.natAbs_mul, Int.natCast_mul]
  have h2 : -((a * b).natAbs : Int) ≤ a * b := neg_natAbs_le_self (a * b)
  rw [h1] at h2
  exact h2

theorem l1Bound_nonneg (x : ZOmega) : 0 ≤ x.l1Bound := by
  simp only [l1Bound]
  exact Int.add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem norm2_le_l1Bound_sq (x : ZOmega) : x.norm2 ≤ x.l1Bound * x.l1Bound := by
  cases x with | mk xa xb =>
  simp only [norm2, l1Bound]
  have ha : (xa.natAbs : Int) * (xa.natAbs : Int) = xa * xa := natAbs_mul_self xa
  have hb : (xb.natAbs : Int) * (xb.natAbs : Int) = xb * xb := natAbs_mul_self xb
  have hab : -((xa.natAbs : Int) * (xb.natAbs : Int)) ≤ xa * xb := neg_le_of_natAbs_le xa xb
  have hnn : 0 ≤ (xa.natAbs : Int) * (xb.natAbs : Int) :=
    Int.mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hexp : ((xa.natAbs : Int) + (xb.natAbs : Int)) * ((xa.natAbs : Int) + (xb.natAbs : Int)) =
      (xa.natAbs : Int) * (xa.natAbs : Int) +
      2 * ((xa.natAbs : Int) * (xb.natAbs : Int)) +
      (xb.natAbs : Int) * (xb.natAbs : Int) := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    have hc : (xb.natAbs : Int) * (xa.natAbs : Int) = (xa.natAbs : Int) * (xb.natAbs : Int) :=
      Int.mul_comm _ _
    omega
  omega

private theorem int_abs_le_of_sq_le {u v : Int} (hv : 0 ≤ v) (hsq : u * u ≤ v * v) :
    -v ≤ u ∧ u ≤ v := by
  constructor
  · by_cases h : -v ≤ u
    · exact h
    · have hlt : v < -u := by omega
      have hm1 : v * v ≤ v * (-u) := Int.mul_le_mul_of_nonneg_left (by omega) hv
      have hm2 : v * (-u) < (-u) * (-u) := Int.mul_lt_mul_of_pos_right hlt (by omega)
      have hm3 : (-u) * (-u) = u * u := Int.neg_mul_neg u u
      omega
  · by_cases h : u ≤ v
    · exact h
    · have hlt : v < u := by omega
      have hm1 : v * v ≤ v * u := Int.mul_le_mul_of_nonneg_left (by omega) hv
      have hm2 : v * u < u * u := Int.mul_lt_mul_of_pos_right hlt (by omega)
      omega

/--
  Core integer Gershgorin / AM-GM bound over Z[omega]:
  For all `z, x, y : ZOmega`,
    `-(z.l1Bound * (x.norm2 + y.norm2)) <= re2 (conj x * z * y)`.
-/
theorem neg_l1Bound_le_re2_mul_conj (z x y : ZOmega) :
    -(z.l1Bound * (x.norm2 + y.norm2)) ≤ (conj x * z * y).re2 := by
  let u := (conj x * z * y).re2
  let v := z.l1Bound * (x.norm2 + y.norm2)
  have hx0 : 0 ≤ x.norm2 := norm2_nonneg x
  have hy0 : 0 ≤ y.norm2 := norm2_nonneg y
  have hz0 : 0 ≤ z.l1Bound := l1Bound_nonneg z
  have hv0 : 0 ≤ v := Int.mul_nonneg hz0 (by omega)
  have h1 : u * u ≤ 4 * (conj x * z * y).norm2 := re2_sq_le_4_norm2 _
  have h2 : (conj x * z * y).norm2 = x.norm2 * z.norm2 * y.norm2 := by
    rw [norm2_mul, norm2_mul, norm2_conj]
  have h3 : 4 * (x.norm2 * y.norm2) ≤ (x.norm2 + y.norm2) * (x.norm2 + y.norm2) := by
    have hdiff : 0 ≤ (x.norm2 - y.norm2) * (x.norm2 - y.norm2) := int_sq_nonneg _
    have hexp1 : (x.norm2 + y.norm2) * (x.norm2 + y.norm2) =
        x.norm2 * x.norm2 + 2 * (x.norm2 * y.norm2) + y.norm2 * y.norm2 := by
      rw [Int.add_mul, Int.mul_add, Int.mul_add, Int.mul_comm y.norm2 x.norm2]; omega
    have hexp2 : (x.norm2 - y.norm2) * (x.norm2 - y.norm2) =
        x.norm2 * x.norm2 - 2 * (x.norm2 * y.norm2) + y.norm2 * y.norm2 := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_comm y.norm2 x.norm2]; omega
    omega
  have h4 : z.norm2 ≤ z.l1Bound * z.l1Bound := norm2_le_l1Bound_sq z
  have h5 : 4 * (x.norm2 * z.norm2 * y.norm2) ≤ v * v := by
    have hrearr1 : 4 * (x.norm2 * z.norm2 * y.norm2) = z.norm2 * (4 * (x.norm2 * y.norm2)) := by
      rw [Int.mul_comm x.norm2 z.norm2, Int.mul_assoc z.norm2 x.norm2 y.norm2]
      rw [← Int.mul_assoc 4 z.norm2, Int.mul_comm 4 z.norm2, Int.mul_assoc]
    have hrearr2 : v * v = (z.l1Bound * z.l1Bound) * ((x.norm2 + y.norm2) * (x.norm2 + y.norm2)) := by
      dsimp only [v]
      rw [Int.mul_assoc, ← Int.mul_assoc (x.norm2 + y.norm2) z.l1Bound,
          Int.mul_comm (x.norm2 + y.norm2) z.l1Bound,
          Int.mul_assoc z.l1Bound (x.norm2 + y.norm2), ← Int.mul_assoc]
    rw [hrearr1, hrearr2]
    have hxy4 : 0 ≤ 4 * (x.norm2 * y.norm2) := Int.mul_nonneg (by omega) (Int.mul_nonneg hx0 hy0)
    have hstep1 : z.norm2 * (4 * (x.norm2 * y.norm2)) ≤
        (z.l1Bound * z.l1Bound) * (4 * (x.norm2 * y.norm2)) :=
      Int.mul_le_mul_of_nonneg_right h4 hxy4
    have hstep2 : (z.l1Bound * z.l1Bound) * (4 * (x.norm2 * y.norm2)) ≤
        (z.l1Bound * z.l1Bound) * ((x.norm2 + y.norm2) * (x.norm2 + y.norm2)) :=
      Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg hz0 hz0)
    exact Int.le_trans hstep1 hstep2
  have hsq : u * u ≤ v * v := Int.le_trans (by rw [← h2]; exact h1) h5
  exact (int_abs_le_of_sq_le hv0 hsq).1

end ZOmega
end MinimalTransposeDeg

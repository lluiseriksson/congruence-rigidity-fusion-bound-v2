/-
  CongruenceRigidity.lean
  Standalone zero-Mathlib Lean 4.36.0 formalization for:
  "Congruence Rigidity and the Fusion Bound: Exact Orbit Suprema,
   Attainment Classification, and Mixed-Regime Gaps for Positive Transfer Kernels"
  Author: Lluis Eriksson (Independent Researcher, Östersund, Sweden)
  License: MIT

  Zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
  All general matrix/spectral/algebraic theorems are proved over an arbitrary
  linearly ordered field `K` (using Lean 4.36.0 core `Lean.Grind.Field` and
  `Lean.Grind.OrderedRing`), covering ℝ and ℚ simultaneously, and constructively
  instantiated at `Rat`.
-/

namespace CongruenceRigidity

open Lean.Grind

section OrderedFieldTheory

variable {K : Type} [Field K] [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K]
         [OrderedRing K]

/-! ## 1. Elementary Order & Field Helpers -/

def ofNatK : Nat → K
  | 0 => 0
  | n + 1 => ofNatK n + 1

def absK [DecidableRel (α := K) (· ≤ ·)] (a : K) : K := if 0 ≤ a then a else -a

theorem sq_nonneg (a : K) : (0 : K) ≤ a * a := by
  rcases Std.IsLinearOrder.le_total (0 : K) a with ha | ha
  · exact OrderedRing.mul_nonneg ha ha
  · have h : (0 : K) ≤ (-a) * (-a) := OrderedRing.mul_nonneg (by grind) (by grind)
    grind

theorem mul_nonneg_of_le {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : c * a ≤ c * b := by
  have h1 : (0 : K) ≤ c * (b - a) := OrderedRing.mul_nonneg hc (by grind)
  grind

theorem mul_nonneg_right_of_le {a b c : K} (h : a ≤ b) (hc : (0 : K) ≤ c) : a * c ≤ b * c := by
  have := mul_nonneg_of_le h hc
  grind

theorem mul_ne_zero_of_ne_zero {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : b = a⁻¹ * (a * b) := by grind
  grind

theorem mul_pos_of_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a * b := by
  have hnn : (0 : K) ≤ a * b := OrderedRing.mul_nonneg (by grind) (by grind)
  have hne : a * b ≠ 0 := mul_ne_zero_of_ne_zero (by grind) (by grind)
  grind

theorem mul_lt_of_lt_pos {a b c : K} (h : a < b) (hc : (0 : K) < c) : c * a < c * b := by
  have h1 : (0 : K) < c * (b - a) := mul_pos_of_pos hc (by grind)
  grind

theorem mul_lt_right_of_lt_pos {a b c : K} (h : a < b) (hc : (0 : K) < c) : a * c < b * c := by
  have := mul_lt_of_lt_pos h hc
  grind

theorem inv_pos_of_pos {a : K} (ha : (0 : K) < a) : (0 : K) < a⁻¹ := by
  by_cases h : (0 : K) < a⁻¹
  · exact h
  · exfalso
    have hle : a⁻¹ ≤ 0 := by grind
    have hmul : a * a⁻¹ ≤ a * 0 := mul_nonneg_of_le hle (by grind)
    grind

theorem div_pos_of_pos {a b : K} (ha : (0 : K) < a) (hb : (0 : K) < b) : (0 : K) < a / b := by
  have h1 : a / b = a * b⁻¹ := by grind
  rw [h1]
  exact mul_pos_of_pos ha (inv_pos_of_pos hb)

theorem le_div_of_mul_le {a b c : K} (hc : (0 : K) < c) (h : a * c ≤ b) : a ≤ b / c := by
  have h1 := mul_nonneg_right_of_le h (show (0 : K) ≤ c⁻¹ by have := inv_pos_of_pos hc; grind)
  have h2 : a * c * c⁻¹ = a := by grind
  have h3 : b * c⁻¹ = b / c := by grind
  grind

theorem div_le_of_le_mul {a b c : K} (hc : (0 : K) < c) (h : a ≤ b * c) : a / c ≤ b := by
  have h1 := mul_nonneg_right_of_le h (show (0 : K) ≤ c⁻¹ by have := inv_pos_of_pos hc; grind)
  have h2 : a * c⁻¹ = a / c := by grind
  have h3 : b * c * c⁻¹ = b := by grind
  grind

theorem lt_div_of_mul_lt {a b c : K} (hc : (0 : K) < c) (h : a * c < b) : a < b / c := by
  have h1 := mul_lt_right_of_lt_pos h (inv_pos_of_pos hc)
  have h2 : a * c * c⁻¹ = a := by grind
  have h3 : b * c⁻¹ = b / c := by grind
  grind

theorem mul_lt_of_lt_div {a b c : K} (hc : (0 : K) < c) (h : a < b / c) : a * c < b := by
  have h1 := mul_lt_right_of_lt_pos h hc
  have h2 : b / c * c = b := by grind
  grind

theorem le_of_mul_le_right {a b c : K} (hc : (0 : K) < c) (h : a * c ≤ b * c) : a ≤ b := by
  have h1 := mul_nonneg_right_of_le h (show (0 : K) ≤ c⁻¹ by have := inv_pos_of_pos hc; grind)
  have h2 : a * c * c⁻¹ = a := by grind
  have h3 : b * c * c⁻¹ = b := by grind
  grind

theorem le_of_sq_le_sq {a b : K} (hb : (0 : K) ≤ b) (h : a * a ≤ b * b) :
    a ≤ b := by
  by_cases hab : a ≤ b
  · exact hab
  · exfalso
    have hba : b < a := by grind
    have h1 : b * b ≤ a * b := mul_nonneg_right_of_le (by grind) hb
    have h2 : a * b < a * a := mul_lt_of_lt_pos hba (by grind)
    grind

theorem ofNatK_nonneg (n : Nat) : (0 : K) ≤ ofNatK n := by
  induction n with
  | zero => unfold ofNatK; grind
  | succ k ih => unfold ofNatK; grind

theorem ofNatK_pos {n : Nat} (hn : 0 < n) : (0 : K) < ofNatK n := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    unfold ofNatK
    have := ofNatK_nonneg (K := K) k
    grind

theorem ofNatK_lt_ofNatK {a b : Nat} (h : a < b) : ofNatK (K := K) a < ofNatK (K := K) b := by
  induction h with
  | refl => change ofNatK (K := K) a < ofNatK (K := K) a + 1; grind
  | step _ ih =>
    rename_i m _
    change ofNatK (K := K) a < ofNatK (K := K) m + 1
    grind

section DecOps

variable [DecidableRel (α := K) (· ≤ ·)]

theorem absK_nonneg (a : K) : (0 : K) ≤ absK a := by
  unfold absK; split <;> grind

theorem absK_le_iff {a b : K} : absK a ≤ b ↔ (-b ≤ a ∧ a ≤ b) := by
  unfold absK; split <;> grind

theorem absK_mul (a b : K) : absK (a * b) = absK a * absK b := by
  unfold absK
  split
  · rename_i hab
    split
    · rename_i ha
      split
      · rfl
      · rename_i hb
        by_cases ha0 : a = 0
        · grind
        · exfalso
          have hneg : a * b < 0 := by
            have := mul_lt_of_lt_pos (show b < 0 by grind) (show (0 : K) < a by grind)
            grind
          grind
    · rename_i ha
      split
      · rename_i hb
        by_cases hb0 : b = 0
        · grind
        · exfalso
          have hneg : a * b < 0 := by
            have := mul_lt_right_of_lt_pos (show a < 0 by grind) (show (0 : K) < b by grind)
            grind
          grind
      · grind
  · rename_i hab
    split
    · rename_i ha
      split
      · rename_i hb
        exact absurd (OrderedRing.mul_nonneg ha hb) hab
      · grind
    · rename_i ha
      split
      · grind
      · rename_i hb
        have h1 : (0 : K) ≤ (-a) * (-b) := OrderedRing.mul_nonneg (by grind) (by grind)
        have h2 : (-a) * (-b) = a * b := by grind
        grind

end DecOps

/-! ## 2. Finite Sums over `Fin n` -/

def finSum : ∀ {n : Nat}, (Fin n → K) → K
  | 0, _ => 0
  | _ + 1, f => finSum (fun i => f i.castSucc) + f (Fin.last _)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_zero {n : Nat} : finSum (fun _ : Fin n => (0 : K)) = 0 := by
  induction n with
  | zero => rfl
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_add {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i + g i) = finSum f + finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_neg {n : Nat} (f : Fin n → K) :
    finSum (fun i => -f i) = -finSum f := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_sub {n : Nat} (f g : Fin n → K) :
    finSum (fun i => f i - g i) = finSum f - finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_mul_left {n : Nat} (c : K) (f : Fin n → K) :
    finSum (fun i => c * f i) = c * finSum f := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_mul_right {n : Nat} (f : Fin n → K) (c : K) :
    finSum (fun i => f i * c) = finSum f * c := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih => unfold finSum; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) :
    finSum f = finSum g := by
  rw [funext h]

theorem finSum_le_finSum {n : Nat} {f g : Fin n → K} (h : ∀ i, f i ≤ g i) :
    finSum f ≤ finSum g := by
  induction n with
  | zero => unfold finSum; grind
  | succ _ ih =>
    unfold finSum
    have h1 := ih (fun i => h i.castSucc)
    have h2 := h (Fin.last _)
    grind

theorem finSum_nonneg {n : Nat} {f : Fin n → K} (h : ∀ i, (0 : K) ≤ f i) :
    (0 : K) ≤ finSum f := by
  have h1 := finSum_le_finSum (f := fun _ => (0 : K)) (g := f) h
  rw [finSum_zero] at h1; exact h1

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_const {n : Nat} (c : K) :
    finSum (fun _ : Fin n => c) = ofNatK n * c := by
  induction n with
  | zero => unfold finSum ofNatK; grind
  | succ _ ih => unfold finSum ofNatK; rw [ih]; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_single {n : Nat} (p : Fin n) (v : K) :
    finSum (fun i : Fin n => if i = p then v else 0) = v := by
  induction n with
  | zero => exact Fin.elim0 p
  | succ k ih =>
    unfold finSum
    dsimp only
    by_cases hp : p = Fin.last k
    · subst hp
      have h0 : finSum (fun i : Fin k => if i.castSucc = Fin.last k then v else (0 : K)) = 0 := by
        rw [finSum_congr (g := fun _ => (0 : K)) (fun i => by
          have hne : i.castSucc ≠ Fin.last k := fun heq => Nat.ne_of_lt i.isLt (congrArg Fin.val heq)
          simp [hne])]
        exact finSum_zero
      rw [h0]; simp; grind
    · have hlt : p.val < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp p.isLt)
        (fun heq => hp (Fin.ext heq))
      let p' : Fin k := ⟨p.val, hlt⟩
      have hlast : (if Fin.last k = p then v else (0 : K)) = 0 := by
        have : Fin.last k ≠ p := Ne.symm hp
        simp [this]
      rw [hlast]
      have hcongr : (fun i : Fin k => if i.castSucc = p then v else (0 : K)) =
                    (fun i : Fin k => if i = p' then v else (0 : K)) := by
        funext i
        have hiff : i.castSucc = p ↔ i = p' := by
          constructor
          · intro h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro h; exact Fin.ext (by simpa [p'] using congrArg Fin.val h)
        by_cases hi : i = p'
        · subst hi
          have h1 : p'.castSucc = p := hiff.mpr rfl
          simp [h1]
        · have h1 : i.castSucc ≠ p := mt hiff.mp hi
          simp [hi, h1]
      rw [hcongr, ih p']; grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem finSum_filter_split {n : Nat} (P : Fin n → Bool) (f : Fin n → K) :
    finSum f = finSum (fun i => if P i then f i else 0) +
               finSum (fun i => if P i then 0 else f i) := by
  rw [← finSum_add]
  apply finSum_congr; intro i
  cases P i <;> simp <;> grind

theorem finSum_pos_of_nonneg_of_pos {n : Nat} {f : Fin n → K}
    (hnn : ∀ i, (0 : K) ≤ f i) (p : Fin n) (hp : (0 : K) < f p) : (0 : K) < finSum f := by
  have hsplit : finSum f = finSum (fun i => if i = p then f p else 0) +
                           finSum (fun i => if i = p then 0 else f i) := by
    rw [← finSum_add]
    apply finSum_congr; intro i
    by_cases hi : i = p
    · subst hi; simp; grind
    · simp [hi]; grind
  rw [hsplit, finSum_single]
  have hrest : (0 : K) ≤ finSum (fun i => if i = p then 0 else f i) := by
    apply finSum_nonneg; intro i
    by_cases hi : i = p
    · simp [hi]
    · simp [hi]; exact hnn i
  grind

theorem fin_exists_max {n : Nat} (hn : 0 < n) (f : Fin n → K) :
    ∃ imax : Fin n, ∀ i : Fin n, f i ≤ f imax := by
  induction n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero =>
      refine ⟨⟨0, Nat.zero_lt_one⟩, fun i => ?_⟩
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.isLt)
      rw [hi]; grind
    | succ m =>
      obtain ⟨j, hj⟩ := ih (Nat.succ_pos m) (fun i => f i.castSucc)
      rcases Std.IsLinearOrder.le_total (f j.castSucc) (f (Fin.last (m + 1))) with hle | hle
      · refine ⟨Fin.last (m + 1), fun i => ?_⟩
        by_cases hi : i = Fin.last (m + 1)
        · rw [hi]; grind
        · have hlt : i.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
            (fun heq => hi (Fin.ext heq))
          have hi' : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
          rw [hi']; have := hj ⟨i.val, hlt⟩; grind
      · refine ⟨j.castSucc, fun i => ?_⟩
        by_cases hi : i = Fin.last (m + 1)
        · rw [hi]; exact hle
        · have hlt : i.val < m + 1 := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp i.isLt)
            (fun heq => hi (Fin.ext heq))
          have hi' : i = Fin.castSucc ⟨i.val, hlt⟩ := Fin.ext rfl
          rw [hi']; exact hj ⟨i.val, hlt⟩

theorem fin_exists_min {n : Nat} (hn : 0 < n) (f : Fin n → K) :
    ∃ imin : Fin n, ∀ i : Fin n, f imin ≤ f i := by
  obtain ⟨imax, himax⟩ := fin_exists_max hn (fun i => -f i)
  refine ⟨imax, fun i => ?_⟩
  have := himax i; grind

/-! ## 3. Section 2: Quadratic-Form Congruence Rigidity & Cross-Ratio Invariance -/

def diagCongr {n : Nat} (d : Fin n → K) (M : Fin n → Fin n → K) : Fin n → Fin n → K :=
  fun i j => d i * M i j * d j

def quadForm {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : K :=
  finSum (fun i => finSum (fun j => x i * M i j * x j))

def innerProd {n : Nat} (x y : Fin n → K) : K :=
  finSum (fun i => x i * y i)

def matVec {n : Nat} (M : Fin n → Fin n → K) (x : Fin n → K) : Fin n → K :=
  fun i => finSum (fun j => M i j * x j)

def IsPosDef {n : Nat} (M : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∃ i, x i ≠ 0) → (0 : K) < quadForm M x

def IsNegDef {n : Nat} (M : Fin n → Fin n → K) : Prop :=
  ∀ x : Fin n → K, (∃ i, x i ≠ 0) → quadForm M x < (0 : K)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Lemma 2.1 (Change of variable): `q_{D M D}(x) = q_M(D x)`. -/
theorem quadForm_congr {n : Nat} (M : Fin n → Fin n → K) (d x : Fin n → K) :
    quadForm (diagCongr d M) x = quadForm M (fun i => d i * x i) := by
  unfold quadForm diagCongr
  apply finSum_congr; intro i
  apply finSum_congr; intro j
  grind

/-- Theorem 2.2a (Positive definiteness is a congruence invariant). -/
theorem posDef_congr_iff {n : Nat} (M : Fin n → Fin n → K) (d : Fin n → K)
    (hd : ∀ i, d i ≠ 0) :
    IsPosDef (diagCongr d M) ↔ IsPosDef M := by
  constructor
  · intro hD x ⟨i0, hi0⟩
    let y : Fin n → K := fun i => x i / d i
    have hy0 : y i0 ≠ 0 := by have := hd i0; grind
    have hpos := hD y ⟨i0, hy0⟩
    rw [quadForm_congr] at hpos
    have hxy : (fun i => d i * y i) = x := by
      funext i; have := hd i; grind
    rw [hxy] at hpos; exact hpos
  · intro hM x ⟨i0, hi0⟩
    rw [quadForm_congr]
    exact hM (fun i => d i * x i) ⟨i0, by have := hd i0; grind⟩

/-- Theorem 2.2b (Negative definiteness is a congruence invariant). -/
theorem negDef_congr_iff {n : Nat} (M : Fin n → Fin n → K) (d : Fin n → K)
    (hd : ∀ i, d i ≠ 0) :
    IsNegDef (diagCongr d M) ↔ IsNegDef M := by
  constructor
  · intro hD x ⟨i0, hi0⟩
    let y : Fin n → K := fun i => x i / d i
    have hy0 : y i0 ≠ 0 := by have := hd i0; grind
    have hneg := hD y ⟨i0, hy0⟩
    rw [quadForm_congr] at hneg
    have hxy : (fun i => d i * y i) = x := by
      funext i; have := hd i; grind
    rw [hxy] at hneg; exact hneg
  · intro hM x ⟨i0, hi0⟩
    rw [quadForm_congr]
    exact hM (fun i => d i * x i) ⟨i0, by have := hd i0; grind⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Lemma 2.3 (Congruence invariance of cross-ratios). -/
theorem crossRatio_congr {n : Nat} (M : Fin n → Fin n → K) (d : Fin n → K)
    (hd : ∀ i, d i ≠ 0) (hM : ∀ i j, M i j ≠ 0) (i j k l : Fin n) :
    ((diagCongr d M i k) * (diagCongr d M j l)) /
      ((diagCongr d M j k) * (diagCongr d M i l)) =
    (M i k * M j l) / (M j k * M i l) := by
  unfold diagCongr
  have hi := hd i; have hj := hd j; have hk := hd k; have hl := hd l
  have hjk := hM j k; have hil := hM i l
  grind

/-! ## 4. Section 3: Unconditional Hopf–Dobrushin–Birkhoff Contraction Bound -/

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Exact algebraic identity: `4 * A * (1 - B) = (1 + S)^2 - t^2`. -/
theorem four_mul_A_one_sub_B (A B : K) :
    let S := A - B
    let t := A + B - 1
    4 * (A * (1 - B)) = (1 + S) * (1 + S) - t * t := by grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Exact algebraic identity: `4 * B * (1 - A) = (1 - S)^2 - t^2`. -/
theorem four_mul_B_one_sub_A (A B : K) :
    let S := A - B
    let t := A + B - 1
    4 * (B * (1 - A)) = (1 - S) * (1 - S) - t * t := by grind

/-- Theorem 3.1 (Master Hopf–Dobrushin algebraic inequality):
    If `B*(1 - A) >= phi * A*(1 - B)`, then
    `(1 - S)^2 - phi*(1 + S)^2 >= (1 - phi)*t^2`. -/
theorem hopf_algebraic_master {A B phi : K}
    (hcross : phi * (A * (1 - B)) ≤ B * (1 - A)) :
    let S := A - B
    let t := A + B - 1
    (1 - phi) * (t * t) ≤ (1 - S) * (1 - S) - phi * ((1 + S) * (1 + S)) := by
  intro S t
  have hid : (1 - S) * (1 - S) - phi * ((1 + S) * (1 + S)) - (1 - phi) * (t * t) =
             4 * (B * (1 - A) - phi * (A * (1 - B))) := by grind
  have h4 : (0 : K) ≤ 4 * (B * (1 - A) - phi * (A * (1 - B))) :=
    OrderedRing.mul_nonneg (by grind) (by grind)
  grind

/-- Corollary of Theorem 3.1: `(1 - S)^2 >= phi * (1 + S)^2` for `phi <= 1`. -/
theorem hopf_dobrushin_sq {A B phi : K}
    (hphi_le : phi ≤ 1)
    (hcross : phi * (A * (1 - B)) ≤ B * (1 - A)) :
    let S := A - B
    phi * ((1 + S) * (1 + S)) ≤ (1 - S) * (1 - S) := by
  intro S
  have hm := hopf_algebraic_master hcross
  have hnn : (0 : K) ≤ (1 - phi) * ((A + B - 1) * (A + B - 1)) :=
    OrderedRing.mul_nonneg (by grind) (sq_nonneg _)
  grind

/-- Theorem 3.1a (Dobrushin bound with `phi = mu^2`): `S <= (1 - mu) / (1 + mu)`. -/
theorem hopf_dobrushin_bound_mu {A B mu : K}
    (hS1 : A - B ≤ 1)
    (hmu0 : (0 : K) < mu) (hmu1 : mu ≤ 1)
    (hcross : (mu * mu) * (A * (1 - B)) ≤ B * (1 - A)) :
    A - B ≤ (1 - mu) / (1 + mu) := by
  let S := A - B
  have hphi_le : mu * mu ≤ 1 := by
    have h1 := mul_nonneg_right_of_le hmu1 (show (0 : K) ≤ mu by grind)
    grind
  have hsq := hopf_dobrushin_sq hphi_le hcross
  have hsq2 : (mu * (1 + S)) * (mu * (1 + S)) ≤ (1 - S) * (1 - S) := by grind
  have hlin := le_of_sq_le_sq (by grind) hsq2
  exact le_div_of_mul_le (by grind) (by grind)

/-- Rigidity core of Theorem 5.1: Equality at `phi < 1` forces `A + B = 1` (i.e. `t = 0`). -/
theorem hopf_dobrushin_equality_forces_balance {A B phi : K}
    (hphi_lt : phi < 1)
    (hcross : phi * (A * (1 - B)) ≤ B * (1 - A))
    (heq : (1 - (A - B)) * (1 - (A - B)) = phi * ((1 + (A - B)) * (1 + (A - B)))) :
    A + B = 1 := by
  have hm := hopf_algebraic_master hcross
  have hnn : (0 : K) ≤ (1 - phi) * ((A + B - 1) * (A + B - 1)) :=
    OrderedRing.mul_nonneg (by grind) (sq_nonneg _)
  have hprod0 : (1 - phi) * ((A + B - 1) * (A + B - 1)) = 0 := by grind
  have ht2 : (A + B - 1) * (A + B - 1) = 0 := by
    by_cases h : (A + B - 1) * (A + B - 1) = 0
    · exact h
    · exact absurd hprod0 (mul_ne_zero_of_ne_zero (show 1 - phi ≠ 0 by grind) h)
  have ht0 : A + B - 1 = 0 := by
    by_cases h : A + B - 1 = 0
    · exact h
    · exact absurd ht2 (mul_ne_zero_of_ne_zero h h)
  grind

/-- Theorem 3.1b (Row-stochastic oscillation contraction via Hopf–Dobrushin):
    For any strictly positive row-stochastic matrix `P` with cross-ratio lower bound `mu^2`,
    and any vector `v` with `m <= v_k <= M`,
    `| (Pv)_i - (Pv)_j | <= ((1 - mu)/(1 + mu)) * (M - m)`. -/
theorem stochastic_oscillation_contraction [DecidableRel (α := K) (· ≤ ·)] {n : Nat}
    (P : Fin n → Fin n → K) (mu : K)
    (hPpos : ∀ i j, (0 : K) < P i j)
    (hrow : ∀ i, finSum (fun k => P i k) = 1)
    (hmu0 : (0 : K) < mu) (hmu1 : mu ≤ 1)
    (hcross : ∀ i j k l, (mu * mu) * (P i k * P j l) ≤ P j k * P i l)
    (i j : Fin n) (v : Fin n → K) (m M : K)
    (hm : ∀ k, m ≤ v k) (hM : ∀ k, v k ≤ M) :
    absK (finSum (fun k => P i k * v k) - finSum (fun k => P j k * v k)) ≤
      ((1 - mu) / (1 + mu)) * (M - m) := by
  let isPos : Fin n → Bool := fun k => decide (P j k ≤ P i k)
  let A := finSum (fun k => if isPos k then P i k else 0)
  let B := finSum (fun k => if isPos k then P j k else 0)
  let A' := finSum (fun k => if isPos k then 0 else P i k)
  let B' := finSum (fun k => if isPos k then 0 else P j k)
  have hAA' : A + A' = 1 := by
    have h := finSum_filter_split isPos (fun k => P i k)
    rw [hrow i] at h; exact h.symm
  have hBB' : B + B' = 1 := by
    have h := finSum_filter_split isPos (fun k => P j k)
    rw [hrow j] at h; exact h.symm
  have hA'_eq : A' = 1 - A := by grind
  have hB'_eq : B' = 1 - B := by grind
  have hB_le_A : B ≤ A := by
    apply finSum_le_finSum; intro k
    change (if decide (P j k ≤ P i k) then P j k else 0) ≤
           (if decide (P j k ≤ P i k) then P i k else 0)
    by_cases h : P j k ≤ P i k <;> simp [h] <;> grind
  have hB_nn : (0 : K) ≤ B := by
    apply finSum_nonneg; intro k
    cases isPos k <;> simp <;> (have := hPpos j k; grind)
  have hA_le_1 : A ≤ 1 := by
    have hA'_nn : (0 : K) ≤ A' := by
      apply finSum_nonneg; intro k
      cases isPos k <;> simp <;> (have := hPpos i k; grind)
    grind
  have hsum_cross : (mu * mu) * (A * (1 - B)) ≤ B * (1 - A) := by
    rw [← hA'_eq, ← hB'_eq]
    have hLHS : (mu * mu) * (A * B') =
        finSum (fun k => finSum (fun l =>
          (mu * mu) * ((if isPos k then P i k else 0) * (if isPos l then 0 else P j l)))) := by
      have h1 : ∀ k : Fin n,
          finSum (fun l => (mu * mu) * ((if isPos k then P i k else 0) * (if isPos l then 0 else P j l))) =
          (mu * mu) * ((if isPos k then P i k else 0) * B') := by
        intro k
        rw [finSum_mul_left, finSum_mul_left]
      rw [finSum_congr h1, finSum_mul_left, finSum_mul_right]
    have hRHS : B * A' =
        finSum (fun k => finSum (fun l =>
          (if isPos k then P j k else 0) * (if isPos l then 0 else P i l))) := by
      have h1 : ∀ k : Fin n,
          finSum (fun l => (if isPos k then P j k else 0) * (if isPos l then 0 else P i l)) =
          (if isPos k then P j k else 0) * A' := by
        intro k; rw [finSum_mul_left]
      rw [finSum_congr h1, finSum_mul_right]
    rw [hLHS, hRHS]
    apply finSum_le_finSum; intro k
    apply finSum_le_finSum; intro l
    cases hk : isPos k <;> cases hl : isPos l
    · simp; grind
    · simp; grind
    · simp; exact hcross i j k l
    · simp; grind
  have hS_le : A - B ≤ (1 - mu) / (1 + mu) :=
    hopf_dobrushin_bound_mu (by grind) hmu0 hmu1 hsum_cross
  have hdiff_eq : finSum (fun k => P i k * v k) - finSum (fun k => P j k * v k) =
      finSum (fun k => if isPos k then (P i k - P j k) * v k else 0) -
      finSum (fun k => if isPos k then 0 else (P j k - P i k) * v k) := by
    rw [← finSum_sub, finSum_filter_split isPos (fun k => P i k * v k - P j k * v k)]
    have h1 : finSum (fun k => if isPos k then P i k * v k - P j k * v k else 0) =
              finSum (fun k => if isPos k then (P i k - P j k) * v k else 0) := by
      apply finSum_congr; intro k; cases isPos k <;> simp <;> grind
    have h2 : finSum (fun k => if isPos k then 0 else P i k * v k - P j k * v k) =
              -finSum (fun k => if isPos k then 0 else (P j k - P i k) * v k) := by
      rw [← finSum_neg]; apply finSum_congr; intro k; cases isPos k <;> simp <;> grind
    rw [h1, h2]; grind
  have hpos_sum : finSum (fun k => if isPos k then P i k - P j k else 0) = A - B := by
    change finSum (fun k => if isPos k then P i k - P j k else 0) =
           finSum (fun k => if isPos k then P i k else 0) -
           finSum (fun k => if isPos k then P j k else 0)
    rw [← finSum_sub]; apply finSum_congr; intro k; cases isPos k <;> simp <;> grind
  have hneg_sum : finSum (fun k => if isPos k then 0 else P j k - P i k) = A - B := by
    have hBA : B' - A' = A - B := by grind
    rw [← hBA]
    change finSum (fun k => if isPos k then 0 else P j k - P i k) =
           finSum (fun k => if isPos k then 0 else P j k) -
           finSum (fun k => if isPos k then 0 else P i k)
    rw [← finSum_sub]; apply finSum_congr; intro k; cases isPos k <;> simp <;> grind
  have hpos_nn : ∀ k, (0 : K) ≤ (if isPos k then P i k - P j k else 0) := by
    intro k; change (0 : K) ≤ (if decide (P j k ≤ P i k) then P i k - P j k else 0)
    by_cases h : P j k ≤ P i k <;> simp [h] <;> grind
  have hneg_nn : ∀ k, (0 : K) ≤ (if isPos k then 0 else P j k - P i k) := by
    intro k; change (0 : K) ≤ (if decide (P j k ≤ P i k) then 0 else P j k - P i k)
    by_cases h : P j k ≤ P i k <;> simp [h] <;> grind
  have hU1 : finSum (fun k => if isPos k then (P i k - P j k) * v k else 0) ≤ (A - B) * M := by
    rw [← hpos_sum, ← finSum_mul_right]
    apply finSum_le_finSum; intro k
    cases h : isPos k
    · simp; grind
    · simp; exact mul_nonneg_of_le (hM k) (by have := hpos_nn k; rw [h] at this; exact this)
  have hL2 : (A - B) * m ≤ finSum (fun k => if isPos k then 0 else (P j k - P i k) * v k) := by
    rw [← hneg_sum, ← finSum_mul_right]
    apply finSum_le_finSum; intro k
    cases h : isPos k
    · simp; exact mul_nonneg_of_le (hm k) (by have := hneg_nn k; simp [h] at this; exact this)
    · simp; grind
  have hL1 : (A - B) * m ≤ finSum (fun k => if isPos k then (P i k - P j k) * v k else 0) := by
    rw [← hpos_sum, ← finSum_mul_right]
    apply finSum_le_finSum; intro k
    cases h : isPos k
    · simp; grind
    · simp; exact mul_nonneg_of_le (hm k) (by have := hpos_nn k; rw [h] at this; exact this)
  have hU2 : finSum (fun k => if isPos k then 0 else (P j k - P i k) * v k) ≤ (A - B) * M := by
    rw [← hneg_sum, ← finSum_mul_right]
    apply finSum_le_finSum; intro k
    cases h : isPos k
    · simp; exact mul_nonneg_of_le (hM k) (by have := hneg_nn k; simp [h] at this; exact this)
    · simp; grind
  have hMm_nn : (0 : K) ≤ M - m := by
    have := hm i; have := hM i; grind
  have hbound : (A - B) * (M - m) ≤ ((1 - mu) / (1 + mu)) * (M - m) :=
    mul_nonneg_right_of_le hS_le hMm_nn
  apply absK_le_iff.mpr
  rw [hdiff_eq]
  grind

/-- Theorem 3.1c (COMPLETE UNCONDITIONAL HOPF–BIRKHOFF SPECTRAL BOUND):
    For ANY entrywise-positive matrix `T` with cross-ratio lower bound `mu^2` (`0 < mu <= 1`),
    ANY strictly positive eigenvector `Ω` (`T Ω = ρ Ω`, `ρ > 0`), and ANY nonzero eigenvector `u`
    (`T u = λ u`) orthogonal to `Ω` (`⟨Ω, u⟩ = 0`), we have `|λ| <= ((1 - mu)/(1 + mu)) * ρ`. -/
theorem hopf_eigenpair_bound [DecidableRel (α := K) (· ≤ ·)] {n : Nat}
    (T : Fin n → Fin n → K) (mu : K)
    (hTpos : ∀ i j, (0 : K) < T i j)
    (hmu0 : (0 : K) < mu) (hmu1 : mu ≤ 1)
    (hcross : ∀ i j k l, (mu * mu) * (T i k * T j l) ≤ T j k * T i l)
    (Ω : Fin n → K) (rho : K)
    (hΩpos : ∀ i, (0 : K) < Ω i) (hrho : (0 : K) < rho)
    (hΩeig : ∀ i, matVec T Ω i = rho * Ω i)
    (u : Fin n → K) (lam : K)
    (hu_nz : ∃ i0, u i0 ≠ 0)
    (hu_orth : innerProd Ω u = 0)
    (hu_eig : ∀ i, matVec T u i = lam * u i) :
    absK lam ≤ ((1 - mu) / (1 + mu)) * rho := by
  obtain ⟨i0, hi0⟩ := hu_nz
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le i0.val) i0.isLt
  let P : Fin n → Fin n → K := fun i j => (T i j * Ω j) / (rho * Ω i)
  have hPpos : ∀ i j, (0 : K) < P i j := fun i j =>
    div_pos_of_pos (mul_pos_of_pos (hTpos i j) (hΩpos j)) (mul_pos_of_pos hrho (hΩpos i))
  have hProw : ∀ i, finSum (fun j => P i j) = 1 := by
    intro i
    have hcongr : (fun j => P i j) = fun j => (T i j * Ω j) * (rho * Ω i)⁻¹ := by
      funext j; grind
    rw [hcongr, finSum_mul_right]
    have h1 : finSum (fun j => T i j * Ω j) = rho * Ω i := hΩeig i
    have hden := mul_pos_of_pos hrho (hΩpos i)
    grind
  have hPcross : ∀ i j k l, (mu * mu) * (P i k * P j l) ≤ P j k * P i l := by
    intro i j k l
    have hden_pos : (0 : K) < (rho * Ω i) * (rho * Ω j) :=
      mul_pos_of_pos (mul_pos_of_pos hrho (hΩpos i)) (mul_pos_of_pos hrho (hΩpos j))
    have hΩkl : (0 : K) < Ω k * Ω l := mul_pos_of_pos (hΩpos k) (hΩpos l)
    have h1 := mul_nonneg_right_of_le (hcross i j k l) (show (0 : K) ≤ Ω k * Ω l by grind)
    have h2 := mul_nonneg_right_of_le h1 (show (0 : K) ≤ ((rho * Ω i) * (rho * Ω j))⁻¹ by
      have := inv_pos_of_pos hden_pos; grind)
    have hri := mul_pos_of_pos hrho (hΩpos i)
    have hrj := mul_pos_of_pos hrho (hΩpos j)
    have hL : (mu * mu) * (P i k * P j l) =
              (mu * mu) * (T i k * T j l) * (Ω k * Ω l) * ((rho * Ω i) * (rho * Ω j))⁻¹ := by
      change (mu * mu) * (((T i k * Ω k) / (rho * Ω i)) * ((T j l * Ω l) / (rho * Ω j))) = _
      grind
    have hR : P j k * P i l =
              (T j k * T i l) * (Ω k * Ω l) * ((rho * Ω i) * (rho * Ω j))⁻¹ := by
      change ((T j k * Ω k) / (rho * Ω j)) * ((T i l * Ω l) / (rho * Ω i)) = _
      grind
    grind
  let v : Fin n → K := fun k => u k / Ω k
  have hPv : ∀ i, finSum (fun k => P i k * v k) = (lam / rho) * v i := by
    intro i
    have hcongr : (fun k => P i k * v k) = fun k => (T i k * u k) * (rho * Ω i)⁻¹ := by
      funext k
      have hΩk := hΩpos k; have hΩi := hΩpos i
      change ((T i k * Ω k) / (rho * Ω i)) * (u k / Ω k) = _
      grind
    rw [hcongr, finSum_mul_right]
    have he : finSum (fun k => T i k * u k) = lam * u i := hu_eig i
    have hΩi := hΩpos i
    grind
  obtain ⟨imax, himax⟩ := fin_exists_max hn v
  obtain ⟨imin, himin⟩ := fin_exists_min hn v
  have hosc_pos : (0 : K) < v imax - v imin := by
    by_cases h : (0 : K) < v imax - v imin
    · exact h
    · exfalso
      have hle := himax imin
      have heq : v imin = v imax := by grind
      let c := v imax
      have hconst : ∀ k, v k = c := fun k => by
        have h1 := himax k; have h2 := himin k; grind
      have hu_eq : ∀ k, u k = c * Ω k := by
        intro k; have hk := hconst k; have hΩk := hΩpos k; grind
      have horth : c * finSum (fun k => Ω k * Ω k) = 0 := by
        rw [← finSum_mul_left]
        have hc : (fun k => c * (Ω k * Ω k)) = fun k => Ω k * u k := by
          funext k; have := hu_eq k; grind
        rw [hc]; exact hu_orth
      have hnorm_pos : (0 : K) < finSum (fun k => Ω k * Ω k) :=
        finSum_pos_of_nonneg_of_pos (fun k => sq_nonneg (Ω k)) i0
          (mul_pos_of_pos (hΩpos i0) (hΩpos i0))
      have hc0 : c = 0 := by
        by_cases h : c = 0
        · exact h
        · exact absurd horth (mul_ne_zero_of_ne_zero h (by grind))
      have : u i0 = 0 := by have := hu_eq i0; grind
      exact hi0 this
  have hcontr := stochastic_oscillation_contraction P mu hPpos hProw hmu0 hmu1 hPcross
    imax imin v (v imin) (v imax) himin himax
  rw [hPv imax, hPv imin] at hcontr
  have hfac : (lam / rho) * v imax - (lam / rho) * v imin = (lam / rho) * (v imax - v imin) := by grind
  rw [hfac, absK_mul] at hcontr
  have habs_osc : absK (v imax - v imin) = v imax - v imin := by unfold absK; split <;> grind
  rw [habs_osc] at hcontr
  have hratio : absK (lam / rho) ≤ (1 - mu) / (1 + mu) := le_of_mul_le_right hosc_pos hcontr
  have habs_div : absK (lam / rho) = absK lam / rho := by
    have h1 : lam / rho = lam * rho⁻¹ := by grind
    rw [h1, absK_mul]
    have h2 : absK rho⁻¹ = rho⁻¹ := by
      have := inv_pos_of_pos hrho; unfold absK; split <;> grind
    rw [h2]; grind
  rw [habs_div] at hratio
  have hmul := mul_nonneg_right_of_le hratio (show (0 : K) ≤ rho by grind)
  have hcancel : absK lam / rho * rho = absK lam := by grind
  grind

/-! ## 5. Section 4: Row-Sum Perron Bound, Concentration, and Both Pure Regimes -/

/-- Row-sum upper bound on Perron root (NO `hSpec` hypothesis!). -/
theorem perron_upper_of_rowSum {n : Nat}
    (T : Fin n → Fin n → K) (Ω : Fin n → K) (rho R : K)
    (hn : 0 < n)
    (hTnn : ∀ i j, (0 : K) ≤ T i j)
    (hΩpos : ∀ i, (0 : K) < Ω i)
    (hΩeig : ∀ i, matVec T Ω i = rho * Ω i)
    (hrow : ∀ i, finSum (fun j => T i j) ≤ R) :
    rho ≤ R := by
  obtain ⟨imax, himax⟩ := fin_exists_max hn Ω
  have h1 : rho * Ω imax = finSum (fun j => T imax j * Ω j) := (hΩeig imax).symm
  have h2 : finSum (fun j => T imax j * Ω j) ≤ finSum (fun j => T imax j * Ω imax) :=
    finSum_le_finSum (fun j => mul_nonneg_of_le (himax j) (hTnn imax j))
  rw [finSum_mul_right] at h2
  have h3 := mul_nonneg_right_of_le (hrow imax) (show (0 : K) ≤ Ω imax by have := hΩpos imax; grind)
  exact le_of_mul_le_right (hΩpos imax) (by grind)

/-- Concentration diagonal `D_ε`: `1` at `{p, q}`, `ε` elsewhere. -/
def concDiag {n : Nat} (p q : Fin n) (eps : K) : Fin n → K :=
  fun i => if i = p ∨ i = q then 1 else eps

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Proposition 4.1a (Full 2x2 block preservation inside the positive-diagonal orbit). -/
theorem concentrate_block_eq {n : Nat} (M : Fin n → Fin n → K) (p q : Fin n) (eps : K) :
    diagCongr (concDiag p q eps) M p p = M p p ∧
    diagCongr (concDiag p q eps) M q q = M q q ∧
    diagCongr (concDiag p q eps) M p q = M p q ∧
    diagCongr (concDiag p q eps) M q p = M q p := by
  unfold diagCongr concDiag
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> grind

/-- Proposition 4.1b (Off-block decay `|(D_ε M D_ε)_ij| <= ε |M_ij|` for `i ∉ {p, q}`). -/
theorem concentrate_off_le [DecidableRel (α := K) (· ≤ ·)] {n : Nat}
    (M : Fin n → Fin n → K) (p q i j : Fin n) (eps : K)
    (heps0 : (0 : K) < eps) (heps1 : eps ≤ 1) (hi : i ≠ p ∧ i ≠ q) :
    absK (diagCongr (concDiag p q eps) M i j) ≤ eps * absK (M i j) := by
  unfold diagCongr concDiag
  have hi' : ¬(i = p ∨ i = q) := fun h => h.elim hi.1 hi.2
  simp [hi']
  rw [absK_mul, absK_mul]
  have habs_eps : absK eps = eps := by unfold absK; split <;> grind
  have hdj_le : absK (if j = p ∨ j = q then (1 : K) else eps) ≤ 1 := by
    by_cases hj : j = p ∨ j = q
    · simp [hj]; unfold absK; split <;> grind
    · simp [hj]; unfold absK; split <;> grind
  rw [habs_eps]
  have hnn : (0 : K) ≤ eps * absK (M i j) :=
    OrderedRing.mul_nonneg (by grind) (absK_nonneg (M i j))
  have h1 := mul_nonneg_of_le hdj_le hnn
  grind

/-- Fluctuation witness `x = Ω_q e_p - Ω_p e_q`. -/
def fluctWitness {n : Nat} (p q : Fin n) (Ω : Fin n → K) : Fin n → K :=
  fun i => (if i = p then Ω q else 0) - (if i = q then Ω p else 0)

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Exact orthogonality `⟨Ω, x⟩ = 0` with zero hypotheses on `Ω`. -/
theorem fluctuation_witness_orth {n : Nat} (p q : Fin n) (Ω : Fin n → K) :
    innerProd Ω (fluctWitness p q Ω) = 0 := by
  unfold innerProd fluctWitness
  have hcongr : (fun i => Ω i * ((if i = p then Ω q else 0) - (if i = q then Ω p else 0))) =
                fun i => (if i = p then Ω p * Ω q else 0) - (if i = q then Ω q * Ω p else 0) := by
    funext i
    by_cases hip : i = p <;> by_cases hiq : i = q <;> simp [hip, hiq] <;> grind
  rw [hcongr, finSum_sub, finSum_single, finSum_single]
  grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Exact norm squared `‖x‖² = Ω_q² + Ω_p²` for `p ≠ q`. -/
theorem fluctuation_witness_normSq {n : Nat} {p q : Fin n} (hpq : p ≠ q) (Ω : Fin n → K) :
    innerProd (fluctWitness p q Ω) (fluctWitness p q Ω) = Ω q * Ω q + Ω p * Ω p := by
  unfold innerProd fluctWitness
  have hcongr : (fun i => ((if i = p then Ω q else 0) - (if i = q then Ω p else 0)) *
                          ((if i = p then Ω q else 0) - (if i = q then Ω p else 0))) =
                fun i => (if i = p then Ω q * Ω q else 0) + (if i = q then Ω p * Ω p else 0) := by
    funext i
    by_cases hip : i = p
    · subst hip; simp [hpq]; grind
    · by_cases hiq : i = q
      · subst hiq; simp [Ne.symm hpq]; grind
      · simp [hip, hiq]; grind
  rw [hcongr, finSum_add, finSum_single, finSum_single]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Exact quadratic-form identity for `T` with `{p,q}` block `[[1, c], [c, 1]]`:
    `⟨x, T x⟩ = (1 - c)*(Ω_q² + Ω_p²) + c*(Ω_p - Ω_q)²`. -/
theorem fluctuation_witness_quad_identity {n : Nat} {p q : Fin n} (hpq : p ≠ q)
    (T : Fin n → Fin n → K) (c : K) (Ω : Fin n → K)
    (hpp : T p p = 1) (hqq : T q q = 1) (hpq_eq : T p q = c) (hqp_eq : T q p = c) :
    quadForm T (fluctWitness p q Ω) =
      (1 - c) * (Ω q * Ω q + Ω p * Ω p) + c * ((Ω p - Ω q) * (Ω p - Ω q)) := by
  unfold quadForm fluctWitness
  have hinner : ∀ i : Fin n,
      finSum (fun j => ((if i = p then Ω q else 0) - (if i = q then Ω p else 0)) *
                       T i j * ((if j = p then Ω q else 0) - (if j = q then Ω p else 0))) =
      ((if i = p then Ω q else 0) - (if i = q then Ω p else 0)) *
        (T i p * Ω q - T i q * Ω p) := by
    intro i
    let xi := (if i = p then Ω q else 0) - (if i = q then Ω p else 0)
    have hc : (fun j => xi * T i j * ((if j = p then Ω q else 0) - (if j = q then Ω p else 0))) =
              fun j => xi * ((if j = p then T i p * Ω q else 0) - (if j = q then T i q * Ω p else 0)) := by
      funext j
      by_cases hjp : j = p <;> by_cases hjq : j = q <;> simp [hjp, hjq] <;> grind
    rw [hc, finSum_mul_left, finSum_sub, finSum_single, finSum_single]
  rw [finSum_congr hinner]
  have houter : (fun i => ((if i = p then Ω q else 0) - (if i = q then Ω p else 0)) *
                          (T i p * Ω q - T i q * Ω p)) =
                fun i => (if i = p then Ω q * (T p p * Ω q - T p q * Ω p) else 0) +
                         (if i = q then (-Ω p) * (T q p * Ω q - T q q * Ω p) else 0) := by
    funext i
    by_cases hip : i = p
    · subst hip; simp [hpq]; grind
    · by_cases hiq : i = q
      · subst hiq; simp [Ne.symm hpq]; grind
      · simp [hip, hiq]; grind
  rw [houter, finSum_add, finSum_single, finSum_single, hpp, hqq, hpq_eq, hqp_eq]
  grind

/-- Theorem 4.2 lower-bound scalar step (valid for ALL `mu ∈ (0, 1]`, including `mu = 1`!):
    For every `t < (1 - mu)/(1 + mu)`, there exists `ε ∈ (0, 1]` with `t < (1 - mu)/(1 + mu + n*ε)`. -/
theorem subdiag_explicit_eps [DecidableRel (α := K) (· ≤ ·)] {mu t : K} {n : Nat}
    (hn : 0 < n) (hmu0 : (0 : K) < mu) (hmu1 : mu ≤ 1)
    (ht : t < (1 - mu) / (1 + mu)) :
    ∃ eps : K, (0 : K) < eps ∧ eps ≤ 1 ∧ t < (1 - mu) / (1 + mu + ofNatK n * eps) := by
  have hn_pos : (0 : K) < ofNatK n := ofNatK_pos hn
  by_cases ht0 : t ≤ 0
  · refine ⟨1, by grind, by grind, ?_⟩
    by_cases hmu_eq : mu = 1
    · subst hmu_eq; grind
    · have hnum_pos : (0 : K) < 1 - mu := by grind
      have hden_pos : (0 : K) < 1 + mu + ofNatK n * 1 := by grind
      have hpos := div_pos_of_pos hnum_pos hden_pos
      grind
  · have ht_pos : (0 : K) < t := by grind
    have hgap : (0 : K) < (1 - mu) - t * (1 + mu) := by
      have := mul_lt_of_lt_div (show (0 : K) < 1 + mu by grind) ht; grind
    have h2tn : (0 : K) < 2 * (t * ofNatK n) :=
      mul_pos_of_pos (by grind) (mul_pos_of_pos ht_pos hn_pos)
    let bound := ((1 - mu) - t * (1 + mu)) / (2 * (t * ofNatK n))
    have hbound_pos : (0 : K) < bound := div_pos_of_pos hgap h2tn
    let eps := if bound ≤ 1 then bound else 1
    have heps_pos : (0 : K) < eps := by
      change (0 : K) < if bound ≤ 1 then bound else 1
      split <;> grind
    have heps_le1 : eps ≤ 1 := by
      change (if bound ≤ 1 then bound else 1) ≤ 1
      split <;> grind
    have heps_le_bound : eps ≤ bound := by
      change (if bound ≤ 1 then bound else 1) ≤ bound
      split <;> grind
    refine ⟨eps, heps_pos, heps_le1, ?_⟩
    have hden_pos : (0 : K) < 1 + mu + ofNatK n * eps := by
      have := mul_pos_of_pos hn_pos heps_pos; grind
    apply lt_div_of_mul_lt hden_pos
    have hmul : eps * (2 * (t * ofNatK n)) ≤ (1 - mu) - t * (1 + mu) := by
      have h1 := mul_nonneg_right_of_le heps_le_bound (show (0 : K) ≤ 2 * (t * ofNatK n) by grind)
      have h2 : bound * (2 * (t * ofNatK n)) = (1 - mu) - t * (1 + mu) := by
        change ((1 - mu) - t * (1 + mu)) / (2 * (t * ofNatK n)) * (2 * (t * ofNatK n)) = _
        grind
      grind
    have htn_eps : (0 : K) < t * (ofNatK n * eps) :=
      mul_pos_of_pos ht_pos (mul_pos_of_pos hn_pos heps_pos)
    grind

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Theorem 4.3 (Super-diagonal regime): Exact Perron-row difference identity at fixed `ε > 0`.
    `(ρ - 1 + alpha)*(Ω_p - Ω_q) = ε * ∑_{k ∉ {p,q}} (M_pk - M_qk)*Ω_k`. -/
theorem superdiag_perron_diff_identity {n : Nat} {p q : Fin n} (hpq : p ≠ q)
    (M : Fin n → Fin n → K) (alpha eps rho : K) (Ω : Fin n → K)
    (hpp : M p p = 1) (hqq : M q q = 1) (hpq_eq : M p q = alpha) (hqp_eq : M q p = alpha)
    (hΩeig : ∀ i, matVec (diagCongr (concDiag p q eps) M) Ω i = rho * Ω i) :
    (rho - 1 + alpha) * (Ω p - Ω q) =
      eps * finSum (fun k => if k = p ∨ k = q then 0 else (M p k - M q k) * Ω k) := by
  have hp_eq : finSum (fun k => diagCongr (concDiag p q eps) M p k * Ω k) = rho * Ω p := hΩeig p
  have hq_eq : finSum (fun k => diagCongr (concDiag p q eps) M q k * Ω k) = rho * Ω q := hΩeig q
  have hsub : rho * Ω p - rho * Ω q =
      finSum (fun k => diagCongr (concDiag p q eps) M p k * Ω k -
                       diagCongr (concDiag p q eps) M q k * Ω k) := by
    rw [finSum_sub, hp_eq, hq_eq]
  have hsplit : finSum (fun k => diagCongr (concDiag p q eps) M p k * Ω k -
                                 diagCongr (concDiag p q eps) M q k * Ω k) =
      ((1 - alpha) * Ω p + (alpha - 1) * Ω q) +
      eps * finSum (fun k => if k = p ∨ k = q then 0 else (M p k - M q k) * Ω k) := by
    rw [← finSum_mul_left]
    have h1 : (1 - alpha) * Ω p + (alpha - 1) * Ω q =
        finSum (fun k => if k = p then (1 - alpha) * Ω p else 0) +
        finSum (fun k => if k = q then (alpha - 1) * Ω q else 0) := by
      rw [finSum_single, finSum_single]
    rw [h1, ← finSum_add, ← finSum_add]
    apply finSum_congr; intro k
    unfold diagCongr concDiag
    by_cases hkp : k = p
    · subst hkp; simp [hpq, hpp, hqp_eq]; grind
    · by_cases hkq : k = q
      · subst hkq; simp [Ne.symm hpq, hqq, hpq_eq]; grind
      · simp [hkp, hkq]; grind
  rw [hsplit] at hsub
  grind

/-! ## 6. Section 4.4: Mixed-Regime Counterexample `M_mix` Exact Algebra -/

/-- Exact PSD decomposition `q_{T(a,b)}(x) = q_{S(a,b)}(x) + (1/4)*(a*x1 - b*x3)^2`
    for `M_mix = [[1, 2, 1/2], [2, 1, 2], [1/2, 2, 1]]` and `D = diag(a, 1, b)`. -/
theorem mixed_counterexample_psd_decomp (a b x1 x2 x3 : K) :
    let qT := (a * a) * (x1 * x1) + (x2 * x2) + (b * b) * (x3 * x3)
              + 2 * ((2 * a) * x1 * x2 + (2 * b) * x2 * x3 + (a * b / 2) * x1 * x3)
    let qS := (3 / 4) * (a * x1 + b * x3) * (a * x1 + b * x3)
              + (x2 * x2) + 4 * (a * x1 + b * x3) * x2
    let qP := ((a * x1 - b * x3) * (a * x1 - b * x3)) / 4
    qT = qS + qP := by
  have h2 : (2 : K) ≠ 0 := by grind
  have h4 : (4 : K) ≠ 0 := by grind
  grind

/-- Exact AM-GM identity for Theorem 4.4: `((3/4)*s + 1)^2 - 3*s = ((3/4)*s - 1)^2 >= 0`. -/
theorem mixed_amgm_bound (s : K) :
    3 * s ≤ ((3 / 4) * s + 1) * ((3 / 4) * s + 1) := by
  have hid : ((3 / 4) * s + 1) * ((3 / 4) * s + 1) - 3 * s =
             ((3 / 4) * s - 1) * ((3 / 4) * s - 1) := by grind
  have hnn : (0 : K) ≤ ((3 / 4) * s - 1) * ((3 / 4) * s - 1) := sq_nonneg _
  grind

/-! ## 7. Section 5: Attainment Rigidity (`γ = 1`) and Section 6: Exchangeable & Domain-Wall Identities -/

/-- Attainment rigidity algebra (Theorem 5.1):
    `B = mu*(1/gamma)*A` and `B = mu*gamma*A` with `A, mu, gamma > 0` forces `gamma = 1`. -/
theorem attainment_gamma_eq_one {A B mu gamma : K}
    (hA : (0 : K) < A) (hmu : (0 : K) < mu) (hgam : (0 : K) < gamma)
    (h1 : B = mu * (1 / gamma) * A) (h2 : B = mu * gamma * A) :
    gamma = 1 := by
  have hdiff0 : (gamma * gamma - 1) * (mu * A) = 0 := by grind
  have hmuA : mu * A ≠ 0 := mul_ne_zero_of_ne_zero (by grind) (by grind)
  have hsq : gamma * gamma = 1 := by
    by_cases h : gamma * gamma = 1
    · exact h
    · exact absurd hdiff0 (mul_ne_zero_of_ne_zero (by grind) hmuA)
  have hle : gamma ≤ 1 := le_of_sq_le_sq (by grind) (by grind)
  have hge : 1 ≤ gamma := le_of_sq_le_sq (by grind) (by grind)
  grind

/-- Exchangeable matrix `E_m = mu * J_m + (1 - mu) * I_m`. -/
def exchMat {m : Nat} (mu : K) : Fin m → Fin m → K :=
  fun i j => if i = j then 1 else mu

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Proposition 6.5a: Constant vector `1` is an eigenvector of `E_m` with eigenvalue `(1 - mu) + m*mu`. -/
theorem exchangeable_const_eigen {m : Nat} (mu : K) (i : Fin m) :
    matVec (exchMat mu) (fun _ => 1) i = (1 - mu) + ofNatK m * mu := by
  unfold matVec exchMat
  have hcongr : (fun j : Fin m => (if i = j then (1 : K) else mu) * 1) =
                fun j : Fin m => (if j = i then 1 - mu else 0) + mu := by
    funext j
    by_cases hij : j = i
    · subst hij; simp; grind
    · simp [hij, Ne.symm hij]; grind
  rw [hcongr, finSum_add, finSum_single, finSum_const]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
/-- Proposition 6.5b: Every zero-sum vector is an eigenvector of `E_m` with eigenvalue `1 - mu`. -/
theorem exchangeable_fluct_eigen {m : Nat} (mu : K) (x : Fin m → K)
    (hsum : finSum x = 0) (i : Fin m) :
    matVec (exchMat mu) x i = (1 - mu) * x i := by
  unfold matVec exchMat
  have hcongr : (fun j : Fin m => (if i = j then (1 : K) else mu) * x j) =
                fun j : Fin m => (if j = i then (1 - mu) * x i else 0) + mu * x j := by
    funext j
    by_cases hij : j = i
    · subst hij; simp; grind
    · simp [hij, Ne.symm hij]; grind
  rw [hcongr, finSum_add, finSum_single, finSum_mul_left, hsum]; grind

/-- Proposition 6.5c: Exchangeable ratio `(1 - mu)/(1 + k*mu)` is strictly decreasing in `k`. -/
theorem exchangeable_ratio_strict_anti {mu : K} {k1 k2 : Nat}
    (hmu0 : (0 : K) < mu) (hmu1 : mu < 1) (hk : k1 < k2) :
    (1 - mu) / (1 + ofNatK k2 * mu) < (1 - mu) / (1 + ofNatK k1 * mu) := by
  have hk1_nn := ofNatK_nonneg (K := K) k1
  have hk2_nn := ofNatK_nonneg (K := K) k2
  have hd1 : (0 : K) < 1 + ofNatK k1 * mu := by
    have := OrderedRing.mul_nonneg hk1_nn (show (0 : K) ≤ mu by grind); grind
  have hd2 : (0 : K) < 1 + ofNatK k2 * mu := by
    have := OrderedRing.mul_nonneg hk2_nn (show (0 : K) ≤ mu by grind); grind
  have hden_lt : 1 + ofNatK k1 * mu < 1 + ofNatK k2 * mu := by
    have := mul_lt_right_of_lt_pos (ofNatK_lt_ofNatK (K := K) hk) hmu0; grind
  apply lt_div_of_mul_lt hd1
  have h1 := mul_lt_of_lt_pos hden_lt (show (0 : K) < 1 - mu by grind)
  have h2 := mul_lt_right_of_lt_pos h1 (inv_pos_of_pos hd2)
  have hL : (1 - mu) / (1 + ofNatK k2 * mu) * (1 + ofNatK k1 * mu) =
            (1 - mu) * (1 + ofNatK k1 * mu) * (1 + ofNatK k2 * mu)⁻¹ := by grind
  have hR : (1 - mu) * (1 + ofNatK k2 * mu) * (1 + ofNatK k2 * mu)⁻¹ = 1 - mu := by grind
  grind

/-- Theorem 6.6 (Exact Domain-Wall Factorization Identity):
    If `a * b = mu`, `0 < mu < 1`, then
    `((1+mu)/(1-mu))*(a - b)^2 - ((1-mu)/(1+mu))*(a + b)^2
     = - (4*mu / (1 - mu^2)) * (1 - a^2) * (1 - b^2)`. -/
theorem domain_wall_factorization {a b mu : K}
    (hmu0 : (0 : K) < mu) (hmu1 : mu < 1) (hab : a * b = mu) :
    ((1 + mu) / (1 - mu)) * ((a - b) * (a - b)) -
      ((1 - mu) / (1 + mu)) * ((a + b) * (a + b)) =
    -((4 * mu / (1 - mu * mu)) * ((1 - a * a) * (1 - b * b))) := by
  have h1m : 1 - mu ≠ 0 := by grind
  have h1p : 1 + mu ≠ 0 := by grind
  have h1m2 : 1 - mu * mu ≠ 0 := by
    have : 1 - mu * mu = (1 - mu) * (1 + mu) := by grind
    grind
  grind

end OrderedFieldTheory

/-! ## 8. Antipodal Ising Block Identity (Theorem 6.2) -/

def spinSign (a b : Bool) : Int := if a = b then 1 else -1

def cfgPlus (L : Nat) : Fin L → Bool := fun _ => false
def cfgMinus (L : Nat) : Fin L → Bool := fun _ => true

def finSumInt : ∀ {n : Nat}, (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => finSumInt (fun i => f i.castSucc) + f (Fin.last _)

def isingExponent {L : Nat} (sigma tau : Fin L → Bool) : Int :=
  finSumInt (fun j => spinSign (sigma j) (tau j))

/-- Theorem 6.2 (Antipodal Ising fusion exponent identity):
    `∑ s(σ+, σ+) = +L`, `∑ s(σ-, σ-) = +L`, `∑ s(σ+, σ-) = -L`, `∑ s(σ-, σ+) = -L`. -/
theorem antipodal_ising_exponents (L : Nat) :
    isingExponent (cfgPlus L) (cfgPlus L) = (L : Int) ∧
    isingExponent (cfgMinus L) (cfgMinus L) = (L : Int) ∧
    isingExponent (cfgPlus L) (cfgMinus L) = -(L : Int) ∧
    isingExponent (cfgMinus L) (cfgPlus L) = -(L : Int) := by
  unfold isingExponent cfgPlus cfgMinus spinSign
  have hpos : ∀ m : Nat, finSumInt (fun _ : Fin m => (1 : Int)) = (m : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => unfold finSumInt; dsimp only; rw [ih]; omega
  have hneg : ∀ m : Nat, finSumInt (fun _ : Fin m => (-1 : Int)) = -(m : Int) := by
    intro m; induction m with
    | zero => rfl
    | succ k ih => unfold finSumInt; dsimp only; rw [ih]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hpos L
  · simpa using hpos L
  · simpa using hneg L
  · simpa using hneg L

/-! ## 9. Constructive Non-Vacuity (`Rat` Model) & Exact Rational Separation -/

theorem rat_model_exists :
    Nonempty (Field Rat) ∧ Nonempty (OrderedRing Rat) ∧ Nonempty (Std.IsLinearOrder Rat) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Exact rational strict separation certificate for Theorem 4.4 (`M_mix`):
    `1/3 < 39/100 < (4 - √3)/(4 + √3) < 2/5 < 47/100 < (2√2 - 1)/(2√2 + 1)`
    certified via exact rational squared inequalities. -/
theorem mixed_strict_separation_rational :
    (1 : Rat) / 3 < 39 / 100 ∧
    (3 : Rat) < (244 / 139) * (244 / 139) ∧
    ((12 : Rat) / 7) * (12 / 7) < 3 ∧
    (2 : Rat) / 5 < 47 / 100 ∧
    ((147 : Rat) / 53) * (147 / 53) < 8 := by
  grind

end CongruenceRigidity

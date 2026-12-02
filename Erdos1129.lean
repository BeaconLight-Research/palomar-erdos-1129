module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

namespace Erdos1129

/-- A node set: $n$ points $-1\le x_1<\dots<x_n\le 1$, written as a strictly increasing map
`Fin n → ℝ` with values in $[-1,1]$. Distinct nodes are needed for the fundamental functions
$l_k$ to be defined (otherwise a division by zero gives a junk value). Ordering the nodes is no
restriction, because everything below is symmetric in the nodes. -/
def IsNodeSet {n : ℕ} (x : Fin n → ℝ) : Prop :=
  StrictMono x ∧ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1

/-- The Lebesgue function $L_x(t)=\sum_k\lvert l_k(t)\rvert$ of the nodes `x`, where
$l_k(t)=\prod_{i\ne k}\frac{t-x_i}{x_k-x_i}$ is the Lagrange basis polynomial `Lagrange.basis`. -/
noncomputable def lebesgueFunction {n : ℕ} (x : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∑ k, |(Lagrange.basis Finset.univ x k).eval t|

/-- The Lebesgue constant $\Lambda(x)=\max_{t\in[-1,1]}L_x(t)$ of the nodes `x`. For a node set,
$L_x$ is continuous, so the supremum is attained. -/
noncomputable def lebesgueConstant {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  sSup (lebesgueFunction x '' Set.Icc (-1 : ℝ) 1)

/-- A canonical node set: a node set that contains both endpoints $x_1=-1$ and $x_n=1$. It exists
only for $n\ge 2$. -/
def IsCanonical {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ (-1 : ℝ) ∈ Set.range x ∧ (1 : ℝ) ∈ Set.range x

/-- `x` is a minimiser: a node set whose Lebesgue constant is at most that of every node set in
$[-1,1]$ with $n$ nodes. -/
def IsMinimiser {n : ℕ} (x : Fin n → ℝ) : Prop :=
  IsNodeSet x ∧ ∀ y : Fin n → ℝ, IsNodeSet y → lebesgueConstant x ≤ lebesgueConstant y

private theorem three_term_formula (x : Fin 3 → ℝ) (t : ℝ) :
    lebesgueFunction x t =
      |(t - x 1) * (t - x 2) / ((x 0 - x 1) * (x 0 - x 2))| +
      |(t - x 0) * (t - x 2) / ((x 1 - x 0) * (x 1 - x 2))| +
      |(t - x 0) * (t - x 1) / ((x 2 - x 0) * (x 2 - x 1))| := by
  have e₀ : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e₁ : (Finset.univ : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  unfold lebesgueFunction
  rw [Fin.sum_univ_three]
  simp [Lagrange.basis, e₀, e₁, e₂, Lagrange.basisDivisor, div_eq_mul_inv,
    mul_comm, mul_left_comm, mul_assoc, add_assoc]

private theorem three_terms_bdd {y : Fin 3 → ℝ} (hy : IsNodeSet y) :
    BddAbove (lebesgueFunction y '' Set.Icc (-1 : ℝ) 1) := by
  let bound (i j k : Fin 3) := 4 / |(y i - y j) * (y i - y k)|
  refine ⟨bound 0 1 2 + bound 1 0 2 + bound 2 0 1, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have dist (i : Fin 3) : |t - y i| ≤ 2 := by
    obtain ⟨h₁, h₂⟩ := hy.2 i
    exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have term (i j k : Fin 3) :
      |(t - y j) * (t - y k) / ((y i - y j) * (y i - y k))| ≤ bound i j k := by
    rw [abs_div, abs_mul]
    apply div_le_div_of_nonneg_right _ (abs_nonneg _)
    calc
      _ ≤ (2 : ℝ) * 2 := mul_le_mul (dist j) (dist k) (abs_nonneg _) (by norm_num)
      _ = 4 := by norm_num
  rw [three_term_formula]
  exact add_le_add (add_le_add (term 0 1 2) (term 1 0 2)) (term 2 0 1)

private theorem value_le_constant {y : Fin 3 → ℝ} (hy : IsNodeSet y)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : lebesgueFunction y t ≤ lebesgueConstant y :=
  le_csSup (three_terms_bdd hy) ⟨t, ht, rfl⟩

-- Measure t from the first node, using u and v for the two successive gaps.
private theorem gap_formula {y : Fin 3 → ℝ} {u v s t : ℝ}
    (hu : 0 < u) (hv : 0 < v) (h₁ : y 1 = y 0 + u)
    (h₂ : y 2 = y 1 + v) (ht : t = y 0 + s) :
    lebesgueFunction y t =
      |s - u| * |s - (u + v)| / (u * (u + v)) +
      |s| * |s - (u + v)| / (u * v) +
      |s| * |s - u| / ((u + v) * v) := by
  rw [three_term_formula]
  have ht₀ : t - y 0 = s := by linarith
  have ht₁ : t - y 1 = s - u := by linarith
  have ht₂ : t - y 2 = s - (u + v) := by linarith
  have h₀₁ : y 0 - y 1 = -u := by linarith
  have h₀₂ : y 0 - y 2 = -(u + v) := by linarith
  have h₁₀ : y 1 - y 0 = u := by linarith
  have h₁₂ : y 1 - y 2 = -v := by linarith
  have h₂₀ : y 2 - y 0 = u + v := by linarith
  have h₂₁ : y 2 - y 1 = v := by linarith
  simp only [ht₀, ht₁, ht₂, h₀₁, h₀₂, h₁₀, h₁₂, h₂₀, h₂₁, abs_div, abs_mul,
    abs_neg, abs_of_pos hu, abs_of_pos hv, abs_of_pos (add_pos hu hv)]

private theorem midpoint_values {y : Fin 3 → ℝ} {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (h₁ : y 1 = y 0 + u) (h₂ : y 2 = y 1 + v) :
    lebesgueFunction y ((y 0 + y 1) / 2) = 1 + u ^ 2 / (2 * (u + v) * v) ∧
    lebesgueFunction y ((y 1 + y 2) / 2) = 1 + v ^ 2 / (2 * (u + v) * u) := by
  constructor
  · rw [gap_formula (s := u / 2) hu hv h₁ h₂ (by linarith)]
    rw [abs_of_neg (show u / 2 - u < 0 by linarith),
      abs_of_neg (show u / 2 - (u + v) < 0 by linarith),
      abs_of_pos (show 0 < u / 2 by linarith)]
    field_simp
    ring
  · rw [gap_formula (s := u + v / 2) hu hv h₁ h₂ (by linarith)]
    rw [abs_of_pos (show 0 < u + v / 2 - u by linarith),
      abs_of_neg (show u + v / 2 - (u + v) < 0 by linarith),
      abs_of_pos (show 0 < u + v / 2 by linarith)]
    field_simp
    ring

private theorem midpoint_bounds {y : Fin 3 → ℝ} (hy : IsNodeSet y) :
    let u := y 1 - y 0
    let v := y 2 - y 1
    1 + u ^ 2 / (2 * (u + v) * v) ≤ lebesgueConstant y ∧
    1 + v ^ 2 / (2 * (u + v) * u) ≤ lebesgueConstant y := by
  dsimp only
  have mid (i j : Fin 3) : (y i + y j) / 2 ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨by linarith [(hy.2 i).1, (hy.2 j).1], by linarith [(hy.2 i).2, (hy.2 j).2]⟩
  have hu := sub_pos.mpr (hy.1 (show (0 : Fin 3) < 1 by decide))
  have hv := sub_pos.mpr (hy.1 (show (1 : Fin 3) < 2 by decide))
  obtain ⟨h₁, h₂⟩ := midpoint_values (y := y) hu hv (by ring) (by ring)
  exact ⟨h₁ ▸ value_le_constant hy (mid 0 1), h₂ ▸ value_le_constant hy (mid 1 2)⟩

private theorem longer_gap_bound {u v : ℝ} (hv : 0 < v) (h : v ≤ u) :
    5 / 4 ≤ 1 + u ^ 2 / (2 * (u + v) * v) := by
  have hu := hv.trans_le h
  have hfrac : 1 / 4 ≤ u ^ 2 / (2 * (u + v) * v) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 * u + v by positivity)]
  linarith

private theorem constant_lower_bound {y : Fin 3 → ℝ} (hy : IsNodeSet y) :
    5 / 4 ≤ lebesgueConstant y := by
  obtain ⟨h₁, h₂⟩ := midpoint_bounds hy
  have hu := sub_pos.mpr (hy.1 (show (0 : Fin 3) < 1 by decide))
  have hv := sub_pos.mpr (hy.1 (show (1 : Fin 3) < 2 by decide))
  rcases le_total (y 2 - y 1) (y 1 - y 0) with h | h
  · exact (longer_gap_bound hv h).trans h₁
  · exact (longer_gap_bound hu h).trans (by simpa only [add_comm (y 1 - y 0) _] using h₂)

private abbrev standardNodes : Fin 3 → ℝ := ![-1, 0, 1]

private theorem standard_canonical : IsCanonical standardNodes := by
  refine ⟨⟨Fin.strictMono_iff_lt_succ.mpr ?_, ?_⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  · intro i
    fin_cases i <;> norm_num [standardNodes]
  · intro i
    fin_cases i <;> norm_num [standardNodes, Set.mem_Icc]

private theorem standard_value {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    lebesgueFunction standardNodes t = 1 + |t| - t ^ 2 := by
  rw [three_term_formula]
  change |(t - 0) * (t - 1) / ((-1 - 0) * (-1 - 1))| +
    |(t - -1) * (t - 1) / ((0 - -1) * (0 - 1))| +
    |(t - -1) * (t - 0) / ((1 - -1) * (1 - 0))| = _
  norm_num [abs_div, abs_mul, abs_of_nonpos (sub_nonpos.mpr ht.2),
    abs_of_nonneg (show 0 ≤ t + 1 by linarith [ht.1])]
  ring

private theorem standard_squares {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (t ≤ 0 → lebesgueFunction standardNodes t = 5 / 4 - (t + 1 / 2) ^ 2) ∧
    (0 ≤ t → lebesgueFunction standardNodes t = 5 / 4 - (t - 1 / 2) ^ 2) := by
  rw [standard_value ht]
  constructor
  · intro h
    rw [abs_of_nonpos h]
    ring
  · intro h
    rw [abs_of_nonneg h]
    ring

private theorem standard_peaks :
    lebesgueFunction standardNodes (-1 / 2) = 5 / 4 ∧
    lebesgueFunction standardNodes (1 / 2) = 5 / 4 := by
  have hl : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr : (1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  rw [(standard_squares hl).1 (by norm_num), (standard_squares hr).2 (by norm_num)]
  norm_num

private theorem standard_constant : lebesgueConstant standardNodes = 5 / 4 := by
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_, 0, ⟨by norm_num, by norm_num⟩, rfl⟩
    · rintro _ ⟨t, ht, rfl⟩
      rcases le_total t 0 with h | h
      · rw [(standard_squares ht).1 h]
        exact sub_le_self _ (sq_nonneg _)
      · rw [(standard_squares ht).2 h]
        exact sub_le_self _ (sq_nonneg _)
  · have ht : (-1 / 2 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    exact standard_peaks.1.symm.trans_le (value_le_constant standard_canonical.1 ht)

private theorem standard_minimiser : IsMinimiser standardNodes := by
  refine ⟨standard_canonical.1, fun y hy => ?_⟩
  rw [standard_constant]
  exact constant_lower_bound hy

private theorem canonical_unique {x : Fin 3 → ℝ} (hc : IsCanonical x) (hm : IsMinimiser x) :
    x = standardNodes := by
  obtain ⟨hx, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hc
  have h₀ : x 0 = -1 := le_antisymm ((hx.1.monotone (Fin.zero_le i)).trans_eq hi) (hx.2 0).1
  have h₂ : x 2 = 1 := le_antisymm (hx.2 2).2 (hj ▸ hx.1.monotone (Fin.le_last j))
  have ha := hx.1 (show (0 : Fin 3) < 1 by decide)
  have hb := hx.1 (show (1 : Fin 3) < 2 by decide)
  rw [h₀] at ha
  rw [h₂] at hb
  have hmax := (hm.2 standardNodes standard_canonical.1).trans_eq standard_constant
  obtain ⟨hl, hr⟩ := midpoint_bounds hx
  have hl' := hl.trans hmax
  have hr' := hr.trans hmax
  rw [h₀, h₂] at hl' hr'
  have hsum : x 1 - -1 + (1 - x 1) = 2 := by ring
  rw [hsum] at hl' hr'
  have left := (div_le_iff₀ (show 0 < 2 * 2 * (1 - x 1) by linarith)).mp
    (show (x 1 - -1) ^ 2 / (2 * 2 * (1 - x 1)) ≤ 1 / 4 by linarith)
  have right := (div_le_iff₀ (show 0 < 2 * 2 * (x 1 - -1) by linarith)).mp
    (show (1 - x 1) ^ 2 / (2 * 2 * (x 1 - -1)) ≤ 1 / 4 by linarith)
  have h₁ : x 1 = 0 :=
    le_antisymm (by nlinarith only [left, sq_nonneg (x 1)])
      (by nlinarith only [right, sq_nonneg (x 1)])
  funext k
  fin_cases k
  · exact h₀
  · exact h₁
  · exact h₂

/--
For $n=3$ the canonical minimiser is $-1,0,1$, with $\Lambda=\frac54$ (Bernstein [Be31], see
[RaVa15, Section 2]).
-/
theorem erdos_1129.variants.three_nodes :
    {x : Fin 3 → ℝ | IsCanonical x ∧ IsMinimiser x} = ({![(-1 : ℝ), 0, 1]} : Set (Fin 3 → ℝ)) ∧
      lebesgueConstant (![(-1 : ℝ), 0, 1] : Fin 3 → ℝ) = 5 / 4 := by
  refine ⟨?_, standard_constant⟩
  ext x
  change (IsCanonical x ∧ IsMinimiser x) ↔ x = standardNodes
  constructor
  · exact fun ⟨hc, hm⟩ => canonical_unique hc hm
  · rintro rfl
    exact ⟨standard_canonical, standard_minimiser⟩

end Erdos1129

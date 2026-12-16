module

public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Bias and variance of Poisson sign monomials

The finite estimates in Lemma 4.1, DOI 10.5281/zenodo.24586581.
At a fixed deterministic time only the independent Poisson laws of the counts
are used. No relation between two times is assumed here.
-/
open Finset Real ProbabilityTheory MeasureTheory Filter
open scoped NNReal Nat
noncomputable section
namespace PrimeNoise
@[expose] public section

/-- Linear control relative to the larger of the two arguments. This inequality
uses no positive lower bound on the smaller argument. -/
theorem exp_gap {z r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) :
    s * (exp (-z * (s-r)) - exp (-z*s)) ≤ r := by
  have h1 : 1 - exp (-(z*r)) ≤ z*r := by linarith [add_one_le_exp (-(z*r))]
  have h2 : 1 - exp (-(z*r)) ≤ 1 := by linarith [exp_pos (-(z*r))]
  have h3 : s * (1 - exp (-(z*r))) ≤ r * exp (z*(s-r)) := by
    have h4 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hrs)
    have h5 := mul_le_mul_of_nonneg_left h2 hr
    have h6 := mul_le_mul_of_nonneg_left (add_one_le_exp (z*(s-r))) hr
    linarith only [h4,h5,h6]
  rw [show -z*s = -z*(s-r) + -(z*r) by ring, exp_add,
    ← mul_one_sub, neg_mul, exp_neg]
  calc
    _ = (s * (1 - exp (-(z*r)))) / exp (z*(s-r)) := by ring
    _ ≤ r := (div_le_iff₀ (exp_pos _)).mpr h3

theorem exp_bias {z d m : ℝ} (hz : 0 ≤ z) (hd : 0 ≤ d) (hm : 0 < m) :
    |exp (-z*d) - exp (-z*m)| ≤ |d-m| / m := by
  rw [le_div_iff₀ hm, mul_comm]
  rcases le_total d m with h | h
  · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hz))
    rw [abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    simpa only [sub_sub_cancel] using exp_gap (z := z) (sub_nonneg.mpr h) (sub_le_self m hd)
  · have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left h (neg_nonpos.mpr hz))
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr he), abs_of_nonneg (sub_nonneg.mpr h)]
    apply (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)).trans
    simpa only [sub_sub_cancel] using exp_gap (z := z) (sub_nonneg.mpr h) (sub_le_self d hm.le)

theorem poisson_sign (r : ℝ≥0) :
    (∫ n, (-1 : ℝ)^n ∂poissonMeasure r) = exp (-2 * (r:ℝ)) := by
  rw [integral_poissonMeasure]
  have h := (NormedSpace.expSeries_div_hasSum_exp (-(r:ℝ))).mul_left (exp (-(r:ℝ)))
  rw [← exp_eq_exp_ℝ, ← exp_add, show -(r:ℝ) + -(r:ℝ) = -2 * (r:ℝ) by ring] at h
  refine HasSum.tsum_eq ?_
  convert h using 1
  ext n
  rw [smul_eq_mul, neg_pow]
  ring

variable {P Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {X : P → Ω → ℕ} {a : P → ℝ≥0} {t : ℝ≥0}

def degree (a : P → ℝ≥0) (A : Finset P) : ℝ := ∑ p ∈ A, (a p : ℝ)
def monomial (X : P → Ω → ℕ) (A : Finset P) (ω : Ω) : ℝ :=
  ∏ p ∈ A, (-1 : ℝ)^(X p ω)

theorem degree_nonneg (a : P → ℝ≥0) (A : Finset P) : 0 ≤ degree a A :=
  sum_nonneg (fun i _ => (a i).coe_nonneg)

omit [IsProbabilityMeasure ν] in
theorem monomial_mean (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν) (A : Finset P) :
    (∫ ω, monomial X A ω ∂ν) = exp (-(2*(t:ℝ)) * degree a A) := by
  have h := hi.precomp (g := (Subtype.val : A → P)) Subtype.val_injective
  have hp := h.integral_fun_prod_comp (f := fun _ n => (-1:ℝ)^n)
    (fun p => (hl p.val).aemeasurable)
    (fun _ => (Measurable.of_discrete (f := fun n : ℕ => (-1:ℝ)^n)).aestronglyMeasurable)
  simp only [monomial, prod_subtype A (fun p => Iff.rfl : ∀ p, p ∈ A ↔ p ∈ A)]
  rw [hp, degree, mul_sum, exp_sum, prod_subtype A (fun p => Iff.rfl : ∀ p, p ∈ A ↔ p ∈ A)]
  refine prod_congr rfl (fun p _ => ?_)
  have hh := (hl p.val).integral_comp (f := fun n => (-1:ℝ)^n)
    (Measurable.of_discrete (f := fun n : ℕ => (-1:ℝ)^n)).aestronglyMeasurable
  rw [poisson_sign, NNReal.coe_mul] at hh
  simpa only [Function.comp_apply, neg_mul, mul_assoc] using hh

theorem monomial_L2 (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν) (A : Finset P) :
    MemLp (monomial X A) 2 ν := by
  apply MemLp.of_bound _ 1
  · filter_upwards with ω
    simp [monomial]
  · exact Finset.aestronglyMeasurable_fun_prod A (fun p _ =>
      ((Measurable.of_discrete (f := fun n : ℕ => (-1 : ℝ)^n)).comp_aemeasurable
        (hl p).aemeasurable).aestronglyMeasurable)

variable [DecidableEq P]

omit [MeasurableSpace Ω] in
theorem monomial_mul (X : P → Ω → ℕ) (A B : Finset P) :
    monomial X A * monomial X B = monomial X ((A ∪ B) \ (A ∩ B)) := by
  ext ω
  let f := fun p => (-1 : ℝ)^(X p ω)
  have h : (A ∩ B) ⊆ (A ∪ B) := inter_subset_left.trans subset_union_left
  have hs : (∏ p ∈ A ∩ B, f p)^2 = 1 := by
    rw [← prod_pow]
    apply prod_eq_one
    intro p _
    unfold f
    rw [← pow_mul, Nat.mul_comm (X p ω), pow_mul, neg_one_sq, one_pow]
  change (∏ p ∈ A, f p) * (∏ p ∈ B, f p) = ∏ p ∈ (A ∪ B) \ (A ∩ B), f p
  rw [← prod_union_inter, ← prod_sdiff (f := f) h, mul_assoc, ← sq, hs, mul_one]

theorem degree_difference (a : P → ℝ≥0) (A B : Finset P) :
    degree a ((A ∪ B) \ (A ∩ B)) = degree a A + degree a B - 2*degree a (A ∩ B) := by
  have h : (A ∩ B) ⊆ (A ∪ B) := inter_subset_left.trans subset_union_left
  unfold degree
  linarith only [sum_sdiff (f := fun p => (a p : ℝ)) h,
    sum_union_inter (s₁ := A) (s₂ := B) (f := fun p => (a p : ℝ))]

theorem monomial_covariance (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν) (A B : Finset P) :
    cov[monomial X A, monomial X B; ν] =
      exp (-(2*(t:ℝ)) * (degree a A + degree a B - 2 * degree a (A ∩ B))) -
      exp (-(2*(t:ℝ)) * (degree a A + degree a B)) := by
  rw [covariance_eq_sub (monomial_L2 hl _) (monomial_L2 hl _), monomial_mul,
    monomial_mean hi hl, monomial_mean hi hl, monomial_mean hi hl, degree_difference,
    ← exp_add, mul_add]


/-- The covariance is nonnegative, at most one and bounded after multiplication
by the sum of the two degrees. This version also allows two zero degrees. -/
theorem covariance_estimates (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν) (A B : Finset P) :
    0 ≤ cov[monomial X A, monomial X B; ν] ∧ cov[monomial X A, monomial X B; ν] ≤ 1 ∧
      (degree a A + degree a B) * cov[monomial X A, monomial X B; ν] ≤
        2 * degree a (A ∩ B) := by
  have hpos := degree_nonneg a ((A ∪ B) \ (A ∩ B))
  rw [degree_difference] at hpos
  have hr : 0 ≤ 2 * degree a (A ∩ B) := mul_nonneg (by norm_num) (degree_nonneg a _)
  have hn : -(2*(t:ℝ)) ≤ 0 := by simp
  rw [monomial_covariance hi hl]
  refine ⟨sub_nonneg.mpr (exp_le_exp.mpr ?_), ?_, exp_gap hr (sub_nonneg.mp hpos)⟩
  · exact mul_le_mul_of_nonpos_left (sub_le_self _ hr) hn
  · exact (sub_le_self _ (exp_pos _).le).trans
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hn hpos))

def exceptional (m d : ℝ) : ℝ := if d < m/2 then 1 else 0

theorem exception_nonneg (m d : ℝ) : 0 ≤ exceptional m d := by
  unfold exceptional
  split <;> norm_num

theorem cost_of_pair {m c d e g : ℝ} (hm : 0 < m) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (he : (d+e)*c ≤ 2*g) :
    c ≤ exceptional m d + exceptional m e + 2*g/m := by
  have hgap : 0 ≤ 2*g/m := by positivity
  by_cases hd : d < m/2
  · rw [show exceptional m d = 1 by simp [exceptional,hd]]
    linarith [exception_nonneg m e]
  by_cases h : e < m/2
  · rw [show exceptional m e = 1 by simp [exceptional,h]]
    linarith [exception_nonneg m d]
  simp only [exceptional, ite_eq_right hd, ite_eq_right h, zero_add]
  rw [le_div_iff₀ hm, mul_comm]
  exact (mul_le_mul_of_nonneg_right (show m ≤ d + e by linarith) hc).trans he

variable {I : Type*} [Fintype I]

def mean (f : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, f i

def sample (X : P → Ω → ℕ) (S : I → Finset P) (c : I → ℝ) (ω : Ω) : ℝ :=
  mean (fun i => c i * monomial X (S i) ω)

def bad (m : ℝ) (a : P → ℝ≥0) (S : I → Finset P) : ℝ :=
  mean (fun i => exceptional m (degree a (S i)))

def deviation (m : ℝ) (a : P → ℝ≥0) (S : I → Finset P) : ℝ :=
  mean (fun i => |degree a (S i) - m|)

def overlap (a : P → ℝ≥0) (S : I → Finset P) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, degree a (S i ∩ S j)

omit [DecidableEq P] in
theorem bad_count (m : ℝ) (a : P → ℝ≥0) (S : I → Finset P) :
    bad m a S = (Fintype.card I : ℝ)⁻¹ *
      ((univ.filter (fun i => degree a (S i) < m/2)).card : ℝ) := by
  rw [bad, mean]
  simp only [exceptional, sum_boole]

omit [DecidableEq P] in
theorem sample_expectation (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν)
    (S : I → Finset P) (c : I → ℝ) :
    (∫ ω, sample X S c ω ∂ν) =
      mean (fun i => c i * exp (-(2*(t:ℝ)) * degree a (S i))) := by
  unfold sample mean
  rw [integral_const_mul, integral_finsetSum]
  · simp_rw [integral_const_mul, monomial_mean hi hl]
  · intro i _
    exact ((monomial_L2 hl _).const_mul (c i)).integrable (by norm_num)

omit [DecidableEq P] in
theorem bias (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν)
    (S : I → Finset P) {c : I → ℝ} (hc : ∀ i, |c i| ≤ 1) {m : ℝ} (hm : 0 < m) :
    |(∫ ω, sample X S c ω ∂ν) - exp (-(2*(t:ℝ)) * m) * mean c| ≤
      deviation m a S / m := by
  rw [sample_expectation hi hl, deviation, mean, mean, mean, mul_left_comm (exp _),
    ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹),
    mul_div_assoc, mul_sum, ← sum_sub_distrib, sum_div]
  refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans ?_) (by positivity)
  apply sum_le_sum
  intro i _
  rw [mul_comm (exp _), ← mul_sub, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hc i)).trans
    (exp_bias (by positivity) (degree_nonneg a _) hm)

omit [DecidableEq P] in
theorem sample_variance
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν)
    (S : I → Finset P) (c : I → ℝ) :
    Var[sample X S c; ν] = (Fintype.card I : ℝ)⁻¹ ^ 2 *
      ∑ i, ∑ j, c i * (c j * cov[monomial X (S i), monomial X (S j); ν]) := by
  have hx : ∀ i, MemLp (fun ω => c i * monomial X (S i) ω) 2 ν :=
    fun i => (monomial_L2 hl _).const_mul _
  unfold sample mean
  rw [variance_const_mul, variance_fun_sum hx]
  simp_rw [covariance_const_mul_left, covariance_const_mul_right]


theorem variance_bound (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν)
    (S : I → Finset P) {c : I → ℝ} (hc : ∀ i, |c i| ≤ 1) {m : ℝ} (hm : 0 < m) :
    Var[sample X S c; ν] ≤ 2 * bad m a S + 2 * overlap a S / m := by
  let b := fun i => exceptional m (degree a (S i))
  let g := fun i j => degree a (S i ∩ S j)
  rw [sample_variance hl]
  calc
    _ ≤ (Fintype.card I : ℝ)⁻¹ ^ 2 *
        ∑ i, ∑ j, (b i + b j + 2*g i j/m) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      obtain ⟨h₁,h₂,h₃⟩ := covariance_estimates hi hl (S i) (S j)
      have hh : c i * c j ≤ 1 := by
        calc
          _ ≤ |c i * c j| := le_abs_self _
          _ = |c i| * |c j| := abs_mul _ _
          _ ≤ 1 * 1 := mul_le_mul (hc i) (hc j) (abs_nonneg _) zero_le_one
          _ = 1 := one_mul _
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left h₁ hh).trans
        (cost_of_pair hm (degree_nonneg a _) h₁ h₂ h₃)
    _ = 2 * bad m a S + 2 * overlap a S / m := by
      change _ = 2 * ((Fintype.card I : ℝ)⁻¹ * ∑ i, b i) +
        2 * ((Fintype.card I : ℝ)⁻¹ ^ 2 * ∑ i, ∑ j, g i j) / m
      simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← sum_div, ← mul_sum]
      by_cases h : (Fintype.card I : ℝ) = 0
      · simp [h]
      field_simp
      ring

/-- The two conclusions of Lemma 4.1 with the original constants. Neither
the coefficient bound nor the degrees depend on the time in this statement. -/
theorem monomial_bounds (hi : iIndepFun X ν)
    (hl : ∀ p, HasLaw (X p) (poissonMeasure (t*a p)) ν)
    (S : I → Finset P) {c : I → ℝ} (hc : ∀ i, |c i| ≤ 1) {m : ℝ} (hm : 0 < m) :
    |(∫ ω, sample X S c ω ∂ν) - exp (-(2*(t:ℝ)) * m) * mean c| ≤
      bad m a S + 2 * deviation m a S / m ∧
    Var[sample X S c; ν] ≤ 2 * bad m a S + 8 * overlap a S / m := by
  have hb : 0 ≤ bad m a S :=
    mul_nonneg (by positivity : 0 ≤ (Fintype.card I : ℝ)⁻¹)
      (sum_nonneg (fun _ _ => exception_nonneg _ _))
  have hd : 0 ≤ deviation m a S / m := by
    unfold deviation mean
    positivity
  have hg : 0 ≤ overlap a S / m := by
    unfold overlap
    apply div_nonneg _ hm.le
    exact mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => degree_nonneg a _)
  constructor
  · refine (bias hi hl S hc hm).trans ?_
    rw [mul_div_assoc]
    linarith
  · refine (variance_bound hi hl S hc hm).trans ?_
    simp only [mul_div_assoc]
    linarith

end
end PrimeNoise

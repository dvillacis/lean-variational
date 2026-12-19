/-
Copyright (c) 2026 David Villacís. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Villacís
-/
import VariationalAnalysis

/-!
# Statements of the main results

Each `example` restates one of the results listed under "Selected results" in `README.md`,
with all its hypotheses written out, and proves it by the library theorem. If a change to the
library alters the statement of one of these theorems (a new hypothesis, a weaker conclusion, a
renamed definition), this file stops compiling. Changing an `example` here is therefore a
breaking change, to be recorded in `CHANGELOG.md`.
-/

open VariationalAnalysis Set Metric Filter Topology Pointwise

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Ekeland's variational principle [Mordukhovich 2018, Thm. 2.13]. -/
example {φ : E → EReal} {x₀ : E} {ε ρ : ℝ} (hφ : LowerSemicontinuous φ)
    (hbdd : ∃ m : ℝ, ∀ x, (m : EReal) ≤ φ x) (hε : 0 < ε) (hρ : 0 < ρ) (hx₀ : φ x₀ ≠ ⊤)
    (hmin : φ x₀ ≤ (⨅ x, φ x) + ε) :
    ∃ z, ‖z - x₀‖ ≤ ρ ∧ φ z ≤ φ x₀ ∧ ∀ x, x ≠ z → φ z < φ x + ↑(ε / ρ * ‖x - z‖) :=
  ekeland_variational_principle hφ hbdd hε hρ hx₀ hmin

/-- The basic extremal principle [Mordukhovich 2018, Thm. 2.3]. -/
example {ι : Type*} [Fintype ι] {Ω : ι → Set E} {x₀ : E} (hext : IsLocallyExtremal Ω x₀)
    (hcl : ∀ i, ∃ r > 0, IsClosed (Ω i ∩ closedBall x₀ r)) :
    ∃ v : ι → StrongDual ℝ E,
      (∀ i, v i ∈ normalCone (Ω i) x₀) ∧ ∑ i, v i = 0 ∧ ∑ i, ‖v i‖ ^ 2 = 1 :=
  hext.exists_mem_normalCone hcl

/-- Normals to intersections [Mordukhovich 2018, Thm. 2.16]. -/
example {Ω₁ Ω₂ : Set E} {x₀ : E} (h₁ : ∃ r > 0, IsClosed (Ω₁ ∩ closedBall x₀ r))
    (h₂ : ∃ r > 0, IsClosed (Ω₂ ∩ closedBall x₀ r))
    (hqc : ∀ v ∈ normalCone Ω₁ x₀, -v ∈ normalCone Ω₂ x₀ → v = 0) :
    normalCone (Ω₁ ∩ Ω₂) x₀ ⊆ normalCone Ω₁ x₀ + normalCone Ω₂ x₀ :=
  normalCone_inter_subset h₁ h₂ hqc

/-- The subdifferential sum rule [Mordukhovich 2018, Thm. 2.19, (2.35)]. -/
example {φ₁ φ₂ : E → EReal} {x₀ : E} {r₁ r₂ : ℝ} (hr₁ : φ₁ x₀ = r₁) (hr₂ : φ₂ x₀ = r₂)
    (h₁ : ∃ ρ > 0, IsClosed (Function.Epi φ₁ univ ∩ closedBall (x₀, r₁) ρ))
    (h₂ : ∃ ρ > 0, IsClosed (Function.Epi φ₂ univ ∩ closedBall (x₀, r₂) ρ))
    (hqc : ∀ v ∈ singularSubdiff φ₁ x₀, -v ∈ singularSubdiff φ₂ x₀ → v = 0) :
    subdiff (fun x ↦ φ₁ x + φ₂ x) x₀ ⊆ subdiff φ₁ x₀ + subdiff φ₂ x₀ :=
  subdiff_add_subset hr₁ hr₂ h₁ h₂ hqc

/-- The Mordukhovich criterion for metric regularity [Mordukhovich 2018, Thm. 3.3(ii)]. -/
example {S : E → Set F} {x₀ : E} {y₀ : F}
    (hcl : ∃ ρ > 0, IsClosed (graph S ∩ closedBall (x₀, y₀) ρ)) (hy₀ : y₀ ∈ S x₀) :
    MetricallyRegularAt S x₀ y₀ ↔ coderivKer S x₀ y₀ = {0} :=
  metricallyRegularAt_iff_coderivKer_eq hcl hy₀

/-- Covering is equivalent to metric regularity [Mordukhovich 2018, Thm. 3.2(i)]. -/
example [Nontrivial E] {S : E → Set F} {x₀ : E} {y₀ : F} (hy₀ : y₀ ∈ S x₀) :
    HasCoveringAt S x₀ y₀ ↔ MetricallyRegularAt S x₀ y₀ :=
  hasCoveringAt_iff_metricallyRegularAt hy₀

/-- The symmetric mean value theorem [Mordukhovich 2018, Thm. 4.11]. -/
example {a b : E} {f : E → ℝ} {U : Set E} (hU : IsOpen U) (hseg : segment ℝ a b ⊆ U)
    (hf : ContinuousOn f U)
    (hqc : ∀ x ∈ openSegment ℝ a b, ∀ v ∈ symmSingularSubdiff (fun y ↦ (f y : EReal)) x,
      v (b - a) = 0 → v = 0) :
    ∃ c ∈ openSegment ℝ a b, ∃ v ∈ symmSubdiff (fun y ↦ (f y : EReal)) c,
      f b - f a = v (b - a) :=
  symmetric_mean_value hU hseg hf hqc

/-- Tangential preduality `N̂ = T*` [Mordukhovich 2018, Prop. 1.9]. -/
example {Ω : Set E} {x₀ : E} (hx₀ : x₀ ∈ Ω) :
    regularNormalCone Ω x₀ = {v | ∀ w ∈ contingentCone Ω x₀, v w ≤ 0} :=
  regularNormalCone_eq_polar_contingentCone hx₀

/-- Rockafellar's theorem: the maximal cyclically monotone mappings are the subdifferentials
of proper l.s.c. convex functions [Mordukhovich 2024, Lemma 1.97]. -/
example {T : E → Set (StrongDual ℝ E)} :
    MaximalCyclicallyMonotone T ↔
      ∃ φ : E → EReal, Convex ℝ (Function.Epi φ univ) ∧ LowerSemicontinuous φ ∧
        (∀ y, φ y ≠ ⊥) ∧ (∃ y, φ y ≠ ⊤) ∧ T = subdiff φ :=
  maximalCyclicallyMonotone_iff

end Normed

section NoDimension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For convex sets the limiting and regular normal cones agree
[Mordukhovich 2018, Prop. 1.7]. -/
example {Ω : Set E} {x₀ : E} (hΩ : Convex ℝ Ω) :
    normalCone Ω x₀ = regularNormalCone Ω x₀ :=
  normalCone_eq_regularNormalCone_of_convex hΩ

end NoDimension

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Minty's theorem: a monotone operator is maximal iff `I + T` is onto. -/
example {T : E → Set E} :
    IsMaximalMonotoneOp T ↔ IsMonotoneOp T ∧ ∀ u, ∃ x, u - x ∈ T x :=
  isMaximalMonotoneOp_iff

/-- Local superlinear convergence of the SCD semismooth* Newton method
[Gfrerer–Outrata 2022, Thm. 5.4]. -/
example {F : E → Set E} {xbar : E} (h : IsSCDSemismoothStarAt F (xbar, 0)) {η : ℝ} (hη : 0 < η)
    (κ : ℝ) (happ : ∀ᶠ x in 𝓝 xbar, 0 ∉ F x → (newtonApproxSet F xbar η κ x).Nonempty) :
    ∃ δ > 0, ∀ x₀, ‖x₀ - xbar‖ < δ →
      (∃ x : ℕ → E, x 0 = x₀ ∧ IsSCDNewtonSeq F xbar η κ x) ∧
        ∀ x : ℕ → E, x 0 = x₀ → IsSCDNewtonSeq F xbar η κ x → SCDNewtonConverges F xbar x :=
  h.scdNewton_converges hη κ happ

/-- For continuously prox-regular functions, twice epi-differentiability of `φ` is equivalent
to proto-differentiability of `∂φ` [Mordukhovich 2024, Thm. 1.98]. -/
example {φ : E → EReal} {x₀ g : E}
    (h : ContinuouslyProxRegularFor φ x₀ (InnerProductSpace.toDual ℝ E g)) :
    TwiceEpiDifferentiableAt φ x₀ (InnerProductSpace.toDual ℝ E g) ↔
      ProtoDifferentiableAt (subdiff φ) x₀ (InnerProductSpace.toDual ℝ E g) :=
  h.twiceEpiDifferentiableAt_iff_protoDifferentiableAt

open InnerProductSpace in
/-- Removing graph nonemptiness breaks Thms. 5.2, 5.4, 5.6 and Cor. 5.9.
The empty operator satisfies the remaining hypotheses, even for every modulus. -/
example (κ : ℝ) :
    let T : ℝ → Set ℝ := fun _ ↦ ∅
    IsClosed (graph T) ∧ Convex ℝ (dom T) ∧ IsHypomonotoneOp T ∧
    IsSemilocallyHypomonotoneOn T univ ∧
    (∀ x y z w : ℝ, toDual ℝ ℝ z ∈ regularCoderiv T x y (toDual ℝ ℝ w) →
      κ * ‖w‖ ^ 2 ≤ inner ℝ z w) ∧
    (∀ x y z w : ℝ, toDual ℝ ℝ z ∈ coderiv T x y (toDual ℝ ℝ w) →
      κ * ‖w‖ ^ 2 ≤ inner ℝ z w) ∧
    ¬ IsMaximalMonotoneOp T ∧ ¬ IsStronglyMaximalMonotoneOp T κ := by
  intro T
  have he : graph T = ∅ := rfl
  have hn : ¬ IsMaximalMonotoneOp T := fun h ↦ by
    simpa [he] using h.graph_nonempty
  have hm : IsMonotoneOp T := fun _ _ _ h ↦ (notMem_empty _ h).elim
  have hh := hm.isHypomonotoneOp
  refine ⟨he.symm ▸ isClosed_empty, ?_, hh, hh.isSemilocallyHypomonotoneOn _,
    fun _ _ _ _ h ↦ (notMem_empty _ h.1).elim,
    fun _ _ _ _ h ↦ (notMem_empty _ h.1).elim, hn, fun h ↦ hn h.2.1⟩
  simp [T, VariationalAnalysis.dom, convex_empty]

open InnerProductSpace in
/-- Regular coderivative criterion [Mordukhovich 2018, Thm. 5.2]. -/
example {T : E → Set E} (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) :
    IsMaximalMonotoneOp T ↔ IsHypomonotoneOp T ∧ ∀ x y z w : E,
      toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) → 0 ≤ inner ℝ z w :=
  isMaximalMonotoneOp_iff_regularCoderiv hc hne

omit [FiniteDimensional ℝ E] in
/-- Semilocal monotonicity on convex domains [Mordukhovich 2018, Lemma 5.3]. -/
example {T : E → Set E} (h : IsSemilocallyMonotoneOn T univ) (hc : Convex ℝ (dom T)) :
    IsMonotoneOp T :=
  h.isMonotoneOp hc

open InnerProductSpace in
/-- Semilocal regular coderivative criterion [Mordukhovich 2018, Thm. 5.4]. -/
example {T : E → Set E} (hc : IsClosed (graph T)) (hne : (graph T).Nonempty)
    (hd : Convex ℝ (dom T)) :
    IsMaximalMonotoneOp T ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) → 0 ≤ inner ℝ z w :=
  isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_regularCoderiv hc hne hd

open InnerProductSpace in
/-- Global limiting coderivative criterion [Mordukhovich 2018, Thm. 5.6]. -/
example {T : E → Set E} (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) :
    IsMaximalMonotoneOp T ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) → 0 ≤ inner ℝ z w :=
  isMaximalMonotoneOp_iff_coderiv hc hne

open InnerProductSpace in
/-- Semilocal limiting coderivative criterion [Mordukhovich 2018, Thm. 5.6]. -/
example {T : E → Set E} (hc : IsClosed (graph T)) (hne : (graph T).Nonempty)
    (hd : Convex ℝ (dom T)) :
    IsMaximalMonotoneOp T ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) → 0 ≤ inner ℝ z w :=
  isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv hc hne hd

/-- A sufficient condition for sums, applying [Mordukhovich 2018, Remark 5.7]. -/
example {S T : E → Set E} (hS : IsMaximalMonotoneOp S) (hT : IsMaximalMonotoneOp T)
    (hc : IsClosed (graph fun x ↦ S x + T x)) (hne : (graph fun x ↦ S x + T x).Nonempty)
    (hb : ∀ p ∈ graph (fun x ↦ S x + T x), LocallyBoundedAt (sumAuxMap S T) p)
    (hq : ∀ x a b, a ∈ S x → b ∈ T x →
      ∀ u ∈ coderiv S x a 0, -u ∈ coderiv T x b 0 → u = 0) :
    IsMaximalMonotoneOp (fun x ↦ S x + T x) :=
  hS.add hT hc hne hb hq

open InnerProductSpace in
/-- Global regular coderivative criterion [Mordukhovich 2018, Cor. 5.9]. -/
example {T : E → Set E} {κ : ℝ} (hk : 0 < κ) (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ inner ℝ z w :=
  isStronglyMaximalMonotoneOp_iff_regularCoderiv hk hc hne

open InnerProductSpace in
/-- Global limiting coderivative criterion [Mordukhovich 2018, Cor. 5.9]. -/
example {T : E → Set E} {κ : ℝ} (hk : 0 < κ) (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ inner ℝ z w :=
  isStronglyMaximalMonotoneOp_iff_coderiv hk hc hne

open InnerProductSpace in
/-- Semilocal regular coderivative criterion [Mordukhovich 2018, Cor. 5.9]. -/
example {T : E → Set E} {κ : ℝ} (hk : 0 < κ) (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ inner ℝ z w :=
  isStronglyMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_regularCoderiv hk hc hne hd

open InnerProductSpace in
/-- Semilocal limiting coderivative criterion [Mordukhovich 2018, Cor. 5.9]. -/
example {T : E → Set E} {κ : ℝ} (hk : 0 < κ) (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ inner ℝ z w :=
  isStronglyMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv hk hc hne hd

end Inner

open InnerProductSpace in
/-- Convexity of the domain closure does not suffice in Theorem 5.4
[Mordukhovich 2018, Example 5.5]. -/
example : ∃ T : ℝ → Set ℝ, IsClosed (graph T) ∧ (graph T).Nonempty ∧
    ¬ Convex ℝ (dom T) ∧ Convex ℝ (closure (dom T)) ∧ IsSemilocallyMonotoneOn T univ ∧
    IsSemilocallyHypomonotoneOn T univ ∧
    (∀ x y z w : ℝ, toDual ℝ ℝ z ∈ regularCoderiv T x y (toDual ℝ ℝ w) → 0 ≤ inner ℝ z w) ∧
    ¬ IsMonotoneOp T :=
  ⟨negReciprocal, negReciprocal.isClosed_graph, ⟨(1, -1), by simp [mem_graph_iff, negReciprocal]⟩,
    negReciprocal.not_convex_dom, by rw [negReciprocal.closure_dom]; exact convex_univ,
    negReciprocal.semilocallyMonotone,
    negReciprocal.semilocallyMonotone.isSemilocallyHypomonotoneOn,
    negReciprocal.inner_nonneg_of_mem_regularCoderiv, negReciprocal.not_isMonotoneOp⟩

open InnerProductSpace in
/-- Both coderivative positivity conditions hold without monotonicity
[Mordukhovich 2018, Example 5.8]. -/
example {η : ℝ} (hη : 0 < η) :
    IsClosed (graph (affineStrip η)) ∧ dom (affineStrip η) = univ ∧
    (∀ x y z w : ℝ, toDual ℝ ℝ z ∈ regularCoderiv (affineStrip η) x y (toDual ℝ ℝ w) →
      0 ≤ inner ℝ z w) ∧
    (∀ x y z w : ℝ, toDual ℝ ℝ z ∈ coderiv (affineStrip η) x y (toDual ℝ ℝ w) →
      0 ≤ inner ℝ z w) ∧
    ¬ IsSemilocallyHypomonotoneOn (affineStrip η) univ ∧
    ¬ IsHypomonotoneOp (affineStrip η) ∧ ¬ IsMonotoneOp (affineStrip η) := by
  have hp := affineStrip.inner_nonneg_of_mem_coderiv hη.le
  exact ⟨affineStrip.isClosed_graph η, affineStrip.dom_eq η,
    fun x y z w hz ↦ hp x y z w (regularCoderiv_subset_coderiv hz), hp,
    affineStrip.not_semilocallyHypomonotoneOn η, affineStrip.not_isHypomonotoneOp η,
    affineStrip.not_isMonotoneOp η⟩

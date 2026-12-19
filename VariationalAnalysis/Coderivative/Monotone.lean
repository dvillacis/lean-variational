/-
Copyright (c) 2026 David Villacís. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Villacís
-/
import VariationalAnalysis.Coderivative.Smooth
import VariationalAnalysis.Coderivative.SumRule
import VariationalAnalysis.SCD.Minty
import VariationalAnalysis.SecondOrder.Basic
import VariationalAnalysis.Subdifferential.MeanValueIneq

/-!
# Hypomonotonicity and the regular coderivative

[Mordukhovich 2018, §5.1.1, p. 192]. For the necessity in Theorem 5.2 we use Minty's
parametrization at a perturbation in the direction `z - w` and complete the square.

Theorems 5.2, 5.4, 5.6 and Corollary 5.9 require a nonempty graph. Maximality
implies this by `IsMaximalMonotoneOp.graph_nonempty`, but all the coderivative bounds
hold vacuously on the empty graph.

For sufficiency we apply the mean value inequality to scalarizations of `s • x - y` in
coordinates `s • x + y`, with `s = r + 1`. The bound gives both full range and nonexpansiveness
of this reflected map. Expanding squared norms then yields monotonicity at this single shift.

For Lemma 5.3 we subdivide the segment between two domain points and propagate the
monotonicity inequality along it. In Theorem 5.4 we apply the reflected argument
on a closed ball, choosing the shift for each pair so the mean value argument only
uses normals at interior inputs. Lemma 5.3 then gives global monotonicity.

Example 5.5 (`negReciprocal`) shows that convexity of the closure of the domain
does not suffice in either Lemma 5.3 or Theorem 5.4.

Theorem 5.6 follows from Theorems 5.2 and 5.4 by passing to the limit in the
inner product using `coderiv_eq_outerLimit`.

As an application of Remark 5.7, `IsMaximalMonotoneOp.add` combines Theorem 5.6
with the coderivative sum rule of Theorem 3.9(ii).

Example 5.8 (`affineStrip`) shows why the coderivative criteria need hypomonotonicity
even when the graph is convex and the domain is the whole line.

Corollary 5.9 applies Theorem 5.6 to `T - κI`. We pass the quadratic lower bound
to the limiting coderivative directly, so only the limiting shift rule is needed.
-/

open Filter Topology Set InnerProductSpace
open scoped InnerProductSpace

namespace VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → Set E}

/-- A maximal monotone graph is nonempty. Otherwise even the origin could be added. -/
theorem IsMaximalMonotoneOp.graph_nonempty (h : IsMaximalMonotoneOp T) :
    (graph T).Nonempty := by
  by_contra he
  exact he ⟨(0, 0), h.2 0 0 fun x y hy ↦ (he ⟨(x, y), hy⟩).elim⟩

/-- Inequality (5.1) for graph points in `W` [Mordukhovich 2018]. -/
def IsHypomonotoneOpOn (T : E → Set E) (W : Set (E × E)) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ p ∈ graph T ∩ W, ∀ q ∈ graph T ∩ W,
    -(r * ‖p.1 - q.1‖ ^ 2) ≤ ⟪p.2 - q.2, p.1 - q.1⟫_ℝ

/-- Global hypomonotonicity [Mordukhovich 2018, Def. 5.1(i)]. -/
def IsHypomonotoneOp (T : E → Set E) : Prop := IsHypomonotoneOpOn T univ

/-- Semilocal hypomonotonicity around a domain point [Mordukhovich 2018, Def. 5.1(ii)]. -/
def IsSemilocallyHypomonotoneAt (T : E → Set E) (x : E) : Prop :=
  ∃ U ∈ 𝓝 x, IsHypomonotoneOpOn T (U ×ˢ univ)

/-- Semilocal hypomonotonicity on a set [Mordukhovich 2018, Def. 5.1(ii)]. -/
def IsSemilocallyHypomonotoneOn (T : E → Set E) (s : Set E) : Prop :=
  ∀ x ∈ s ∩ dom T, IsSemilocallyHypomonotoneAt T x

/-- Local hypomonotonicity around a graph point [Mordukhovich 2018, Def. 5.1(iii)]. -/
def IsLocallyHypomonotoneAt (T : E → Set E) (p : E × E) : Prop :=
  ∃ W ∈ 𝓝 p, IsHypomonotoneOpOn T W

/-- The shift formulation of [Mordukhovich 2018, Def. 5.1(i)]. -/
theorem isHypomonotoneOp_iff :
    IsHypomonotoneOp T ↔ ∃ r : ℝ, 0 < r ∧
      IsMonotoneOp (fun x ↦ (fun y ↦ y + r • x) '' T x) := by
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    rintro x u _ ⟨y, hy, rfl⟩ _ ⟨v, hv, rfl⟩
    rw [add_sub_add_comm, ← smul_sub, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq]
    exact neg_le_iff_add_nonneg.mp (h (x, y) ⟨hy, trivial⟩ (u, v) ⟨hv, trivial⟩)
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, ?_⟩
    rintro ⟨x, y⟩ ⟨hy, -⟩ ⟨u, v⟩ ⟨hv, -⟩
    have H := h x u _ ⟨y, hy, rfl⟩ _ ⟨v, hv, rfl⟩
    dsimp at H
    rw [add_sub_add_comm, ← smul_sub, inner_add_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq] at H
    exact neg_le_iff_add_nonneg.mpr H

/-- Monotonicity implies global hypomonotonicity. -/
theorem IsMonotoneOp.isHypomonotoneOp (h : IsMonotoneOp T) : IsHypomonotoneOp T :=
  ⟨1, one_pos, fun p hp q hq ↦ (neg_nonpos.mpr (by positivity)).trans
    (h _ _ _ hp.1 _ hq.1)⟩

/-- Global hypomonotonicity implies semilocal hypomonotonicity on every set. -/
theorem IsHypomonotoneOp.isSemilocallyHypomonotoneOn (h : IsHypomonotoneOp T) (s : Set E) :
    IsSemilocallyHypomonotoneOn T s := by
  intro x _
  exact ⟨univ, univ_mem, by simpa using (show IsHypomonotoneOpOn T univ from h)⟩

/-- Semilocal hypomonotonicity leaves the second coordinate unrestricted. -/
theorem IsSemilocallyHypomonotoneAt.isLocallyHypomonotoneAt {x : E}
    (h : IsSemilocallyHypomonotoneAt T x) (y : E) : IsLocallyHypomonotoneAt T (x, y) := by
  obtain ⟨U, hU, h⟩ := h
  exact ⟨U ×ˢ univ, prod_mem_nhds hU univ_mem, h⟩

private theorem minty_bound {a b : E} (h : 0 ≤ ⟪b, a⟫_ℝ) :
    ‖(a, b)‖ ≤ ‖a + b‖ := by
  rw [Prod.norm_def, max_le_iff]
  rw [real_inner_comm] at h
  have H := norm_add_sq_real a b
  constructor <;> dsimp <;> nlinarith [norm_nonneg (a + b), sq_nonneg ‖a‖, sq_nonneg ‖b‖]

private theorem minty_lower {a b z w : E} {t : ℝ} (ht : 0 < t)
    (h : 0 ≤ ⟪b, a⟫_ℝ) (he : a + b = t • (z - w)) :
    -(t * ⟪z, w⟫_ℝ) ≤ ⟪z, a⟫_ℝ - ⟪w, b⟫_ℝ := by
  rw [show b = t • (z - w) - a by rw [← he]; abel] at h ⊢
  rw [inner_sub_left, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at h
  rw [inner_sub_right, real_inner_smul_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_comm w z]
  have H := sq_nonneg ‖a + t • w‖
  rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm w a, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht] at H
  apply le_of_mul_le_mul_left _ ht
  linarith

variable [FiniteDimensional ℝ E]

/-- Necessity in [Mordukhovich 2018, Thm. 5.2, (5.2)]. The graph membership is included
in the regular coderivative hypothesis. -/
theorem IsMaximalMonotoneOp.inner_nonneg_of_mem_regularCoderiv (hT : IsMaximalMonotoneOp T)
    {x y z w : E} (hz : toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w)) :
    0 ≤ ⟪z, w⟫_ℝ := by
  by_contra! h
  have hn : 0 < ‖z - w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by
    rintro rfl
    rw [real_inner_self_eq_norm_sq] at h
    exact (sq_nonneg _).not_gt h))
  let ε := -⟪z, w⟫_ℝ / (2 * ‖z - w‖)
  have he : 0 < ε := div_pos (neg_pos.mpr h) (by positivity)
  obtain ⟨δ, hd, H⟩ := Metric.mem_nhdsWithin_iff.mp (hz.2 ε he)
  let t := δ / (2 * ‖z - w‖)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨u, hu⟩ := hT.exists_sub_mem (x + y + t • (z - w))
  let v := x + y + t • (z - w) - u
  have hm := hT.1 u x v hu y hz.1
  have hs : u - x + (v - y) = t • (z - w) := by unfold v; abel
  have hb : ‖(u, v) - (x, y)‖ ≤ t * ‖z - w‖ := by
    have B := minty_bound hm
    rw [hs, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at B
    exact B
  have hd' : t * ‖z - w‖ < δ := by
    unfold t
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have H' := H (show (u, v) ∈ Metric.ball (x, y) δ ∩ graph T from
    ⟨Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hb.trans_lt hd'), hu⟩)
  change ⟪z, u - x⟫_ℝ + -⟪w, v - y⟫_ℝ ≤ ε * ‖(u, v) - (x, y)‖ at H'
  have bound := H'.trans (mul_le_mul_of_nonneg_left hb he.le)
  have he' : ε * (2 * ‖z - w‖) = -⟪z, w⟫_ℝ := div_mul_cancel₀ _ (by positivity)
  linarith [minty_lower ht hm hs, congrArg (t * ·) he', mul_neg_of_pos_of_neg ht h]

/-- Apply the mean value inequality to a linear functional in graph coordinates `A`,
extended by infinity off their range, as in (5.4)–(5.6). -/
private theorem graph_scalar_bound {S : Set (E × E)}
    (A : (E × E) →L[ℝ] E) (L : StrongDual ℝ (E × E))
    (ha : IsClosedEmbedding (fun p : S ↦ A p.val)) (C : ℝ)
    {V : Set E} (ho : IsOpen V) (hn : ∀ p ∈ S, A p ∈ V → ∀ v : StrongDual ℝ E,
      v.comp A - L ∈ regularNormalCone S p → ‖v‖ ≤ C)
    (p : S) (b : E) (hseg : segment ℝ (A p.val) b ⊆ V) :
    ∃ q : S, A q.val = b ∧ L q.val - L p.val ≤ C * ‖b - A p.val‖ := by
  classical
  let f : S → E := fun q ↦ A q.val
  let φ : E → EReal := fun y ↦ if h : y ∈ range f then ↑(L h.choose.val) else ⊤
  have he (q : S) : φ (A q.val) = ↑(L q.val) := by
    have h : A q.val ∈ range f := ⟨q, rfl⟩
    unfold φ
    rw [dif_pos h, show h.choose = q from ha.injective h.choose_spec]
  have hl : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : c = ⊤
    · simp [hc]
    have eq : φ ⁻¹' Iic c = f '' {q : S | (L q.val : EReal) ≤ c} := by
      ext y
      change φ y ≤ c ↔ _
      constructor
      · intro hy
        by_cases h : y ∈ range f
        · obtain ⟨q, rfl⟩ := h
          rw [show f q = A q.val from rfl, he] at hy
          exact ⟨q, hy, rfl⟩
        · simp only [φ, dif_neg h] at hy; simp [hc] at hy
      · rintro ⟨q, hq, rfl⟩
        exact (he q).le.trans hq
    rw [eq]
    exact ha.isClosedMap _ (isClosed_le
      (continuous_coe_real_ereal.comp (L.continuous.comp continuous_subtype_val)) continuous_const)
  have hb (y : E) : φ y ≠ ⊥ := by unfold φ; split <;> simp
  obtain ⟨c, hc, x, v, hx, hv, H⟩ := mean_value_ineq (b := b) (he p)
    (fun _ _ ↦ Eventually.of_forall hl) (fun y _ ↦ hb y)
  have bound : φ b - ↑(L p.val) ≤ ↑(C * ‖b - A p.val‖) := by
    by_contra! h
    obtain ⟨M, hM, hM'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    have hV := (tendsto_funNhds_iff.mp hx).1.eventually (ho.mem_nhds (hseg hc))
    obtain ⟨k, hk, hkV⟩ := ((H M hM').and hV).exists
    obtain ⟨r, hr, -⟩ := hv k
    have hx : x k ∈ range f := by
      by_contra h'
      simp only [φ, dif_neg h'] at hr; simp at hr
    obtain ⟨q, hq⟩ := hx
    change A q.val = x k at hq
    have hvq := hv k
    rw [← hq] at hvq
    obtain ⟨ψ, hd, heq, hle⟩ := (mem_regularSubdiff_iff_exists_support (he q)).mp hvq
    have hnorm : ‖v k‖ ≤ C := by
      apply hn q.val q.property (hq.symm ▸ hkV)
      rw [mem_regularNormalCone_iff_exists_localMax q.property]
      refine ⟨fun u ↦ ψ (A u) - L u, (hd.comp q.val A.hasFDerivAt).sub L.hasFDerivAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        (A.continuous.continuousWithinAt (x := q.val) (s := S)).eventually hle]
        with u hu hψ
      change ψ (A u) - L u ≤ ψ (A q.val) - L q.val
      rw [heq, sub_self, sub_nonpos]
      exact EReal.coe_le_coe_iff.mp (hψ.trans (he ⟨u, hu⟩).le)
    apply (EReal.coe_lt_coe_iff.mp hM).not_ge
    exact hk.trans ((le_abs_self _).trans (((v k).le_opNorm (b - A p.val)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))))
  by_cases h : b ∈ range f
  · obtain ⟨q, rfl⟩ := h
    change φ (A q.val) - _ ≤ _ at bound
    rw [he, ← EReal.coe_sub, EReal.coe_le_coe_iff] at bound
    exact ⟨q, rfl, bound⟩
  · simp only [φ, dif_neg h, EReal.top_sub_coe, top_le_iff, EReal.coe_ne_top] at bound

private noncomputable def shiftSum (s : ℝ) : (E × E) →L[ℝ] E :=
  s • ContinuousLinearMap.fst ℝ E E + ContinuousLinearMap.snd ℝ E E

private noncomputable def shiftDiff (s : ℝ) : (E × E) →L[ℝ] E :=
  s • ContinuousLinearMap.fst ℝ E E - ContinuousLinearMap.snd ℝ E E

omit [FiniteDimensional ℝ E] in
private theorem shiftSum_lower {r s : ℝ} {a b : E} (h : -(r * ‖a‖ ^ 2) ≤ ⟪b, a⟫_ℝ) :
    (s - r) * ‖a‖ ≤ ‖s • a + b‖ := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ha)
  apply le_trans _ (real_inner_le_norm (s • a + b) a)
  rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  linarith

private theorem shiftSum_embedding {S : Set (E × E)} (hc : IsClosed S)
    {r s : ℝ} (hr : 0 < r) (hs : r + 1 ≤ s)
    (h : ∀ p ∈ S, ∀ q ∈ S,
      -(r * ‖p.1 - q.1‖ ^ 2) ≤ ⟪p.2 - q.2, p.1 - q.1⟫_ℝ) :
    IsClosedEmbedding (fun p : S ↦ shiftSum s p.val) := by
  have hs0 : 0 < s := by linarith
  have : IsClosed S := hc
  suffices AntilipschitzWith ⟨s + 1, by positivity⟩
      (fun p : S ↦ shiftSum s p.val) from
    this.isClosedEmbedding ((shiftSum (E := E) s).uniformContinuous.comp
      uniformContinuous_subtype_val)
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
  let a := p.val.1 - q.val.1
  let b := p.val.2 - q.val.2
  let d := s • a + b
  have ha : ‖a‖ ≤ ‖d‖ := by
    have H := shiftSum_lower (s := s) (h _ p.property _ q.property)
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith : 1 ≤ s - r)) H
  change max ‖a‖ ‖b‖ ≤ (s + 1) * ‖d‖
  have hb := norm_sub_le d (s • a)
  rw [show d - s • a = b by unfold d; abel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < s)] at hb
  exact max_le (by nlinarith [norm_nonneg d]) (by nlinarith)

/-- In reflected coordinates (5.2) bounds each scalar subgradient by the norm
of the scalarizing vector. -/
private theorem reflected_bound {s : ℝ} (hs : 0 < s)
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) (z : E) (p : E × E) (v : StrongDual ℝ E)
    (hv : v.comp (shiftSum s) - (toDual ℝ E z).comp (shiftDiff s) ∈
      regularNormalCone (graph T) p) : ‖v‖ ≤ ‖z‖ := by
  obtain ⟨w, rfl⟩ := (toDual ℝ E).surjective v
  have he : (toDual ℝ E w).comp (shiftSum s) - (toDual ℝ E z).comp (shiftDiff s) =
      (toDual ℝ E (s • (w - z))).coprod (-toDual ℝ E (-(w + z))) := by
    apply ContinuousLinearMap.ext
    intro u
    change ⟪w, s • u.1 + u.2⟫_ℝ - ⟪z, s • u.1 - u.2⟫_ℝ =
      ⟪s • (w - z), u.1⟫_ℝ + -⟪-(w + z), u.2⟫_ℝ
    rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
      real_inner_smul_left, inner_sub_left, inner_neg_left, inner_add_left]
    ring
  rw [he] at hv
  have h := hpos p.1 p.2 (s • (w - z)) (-(w + z)) hv
  rw [real_inner_smul_left, inner_neg_right, inner_sub_left, inner_add_right,
    inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
    real_inner_comm w z] at h
  rw [LinearIsometryEquiv.norm_map]
  have := nonneg_of_mul_nonneg_right h hs
  nlinarith [norm_nonneg z]

private theorem reflected_pair {S : Set (E × E)} {s : ℝ} (hs : 0 < s)
    (ha : IsClosedEmbedding (fun p : S ↦ shiftSum s p.val))
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) {V : Set E} (ho : IsOpen V)
    (heq : ∀ u ∈ S, shiftSum s u ∈ V → S =ᶠ[𝓝 u] graph T)
    (p q : S) (hseg : segment ℝ (shiftSum s p.val) (shiftSum s q.val) ⊆ V) :
    0 ≤ ⟪q.val.2 - p.val.2, q.val.1 - p.val.1⟫_ℝ := by
  let z := shiftDiff s q.val - shiftDiff s p.val
  obtain ⟨q', he, hb⟩ := graph_scalar_bound (shiftSum s)
    ((toDual ℝ E z).comp (shiftDiff s)) ha ‖z‖ ho (fun u hu hV v hv ↦
      reflected_bound hs hpos z u v
        (by rwa [← regularNormalCone_congr (heq u hu hV)])) p _ hseg
  have hq : q' = q := ha.injective he
  subst q'
  change ⟪z, shiftDiff s q.val⟫_ℝ - ⟪z, shiftDiff s p.val⟫_ℝ ≤ _ at hb
  rw [← inner_sub_right, show shiftDiff s q.val - shiftDiff s p.val = z from rfl,
    real_inner_self_eq_norm_sq] at hb
  have hz : ‖z‖ ≤ ‖shiftSum s q.val - shiftSum s p.val‖ := by
    nlinarith [norm_nonneg z, norm_nonneg (shiftSum s q.val - shiftSum s p.val)]
  have H := pow_le_pow_left₀ (norm_nonneg _) hz 2
  unfold z at H
  rw [← map_sub, ← map_sub] at H
  let a := q.val.1 - p.val.1
  let b := q.val.2 - p.val.2
  change ‖s • a - b‖ ^ 2 ≤ ‖s • a + b‖ ^ 2 at H
  rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_comm] at H
  apply nonneg_of_mul_nonneg_right _ hs
  linarith

/-- Sufficiency in [Mordukhovich 2018, Thm. 5.2]. The nonempty graph assumption
is used on p. 195 and is necessary since (5.2) holds vacuously for the empty graph. -/
theorem IsHypomonotoneOp.isMaximalMonotoneOp (hT : IsHypomonotoneOp T)
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty)
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) : IsMaximalMonotoneOp T := by
  obtain ⟨r, hr, h⟩ := hT
  let s := r + 1
  have hs : 0 < s := by unfold s; positivity
  have ha := shiftSum_embedding hc hr (s := s) le_rfl
    (fun p hp q hq ↦ h p ⟨hp, trivial⟩ q ⟨hq, trivial⟩)
  constructor
  · intro x u y hy v hv
    exact reflected_pair hs ha hpos isOpen_univ (fun _ _ _ ↦ .rfl)
      ⟨(u, v), hv⟩ ⟨(x, y), hy⟩ (subset_univ _)
  · intro x y hxy
    obtain ⟨p, hp⟩ := hne
    obtain ⟨⟨⟨u, v⟩, huv⟩, he, -⟩ := graph_scalar_bound (shiftSum s)
      ((toDual ℝ E 0).comp (shiftDiff s)) ha ‖(0 : E)‖ isOpen_univ
      (fun u _ _ ↦ reflected_bound hs hpos 0 u) ⟨p, hp⟩ (s • x + y) (subset_univ _)
    change s • u + v = s • x + y at he
    have hd : y - v = -(s • (x - u)) := by
      rw [smul_sub]
      linear_combination (norm := abel) -he
    have H := hxy u v huv
    rw [hd, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at H
    have hx : x = u := by
      by_contra hn
      exact (neg_neg_of_pos (mul_pos hs (sq_pos_of_ne_zero
        (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hn))))).not_ge H
    subst u
    rw [add_right_inj] at he
    exact he ▸ huv

/-- Regular coderivative criterion for maximal monotonicity
[Mordukhovich 2018, Thm. 5.2, pp. 192–195]. -/
theorem isMaximalMonotoneOp_iff_regularCoderiv (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) :
    IsMaximalMonotoneOp T ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        0 ≤ ⟪z, w⟫_ℝ :=
  ⟨fun h ↦ ⟨h.1.isHypomonotoneOp, fun _ _ _ _ hz ↦ h.inner_nonneg_of_mem_regularCoderiv hz⟩,
    fun ⟨h, hp⟩ ↦ h.isMaximalMonotoneOp hc hne hp⟩

/-! ### Semilocal monotonicity on convex domains -/

/-- Semilocal monotonicity on `s` [Mordukhovich 2018, (5.9)]. The neighborhood
restricts the inputs only, and the inequality holds for all values at these inputs. -/
def IsSemilocallyMonotoneOn (T : E → Set E) (s : Set E) : Prop :=
  ∀ x ∈ s ∩ dom T, ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, ∀ u ∈ T a, ∀ v ∈ T b,
    0 ≤ ⟪u - v, a - b⟫_ℝ

omit [FiniteDimensional ℝ E] in
/-- Semilocal monotonicity implies global monotonicity when the domain is convex
[Mordukhovich 2018, Lemma 5.3, p. 196]. -/
theorem IsSemilocallyMonotoneOn.isMonotoneOp (h : IsSemilocallyMonotoneOn T univ)
    (hc : Convex ℝ (dom T)) : IsMonotoneOp T := by
  intro b a v hv u hu
  let f : unitInterval → E := fun t ↦ AffineMap.lineMap a b (t : ℝ)
  have hf : Continuous f := by
    unfold f
    simp_rw [AffineMap.lineMap_apply_module']
    fun_prop
  have hd (t : unitInterval) : f t ∈ dom T := hc.lineMap_mem ⟨u, hu⟩ ⟨v, hv⟩ t.property
  choose U hU hm using fun t ↦ h (f t) ⟨trivial, hd t⟩
  obtain ⟨t, ht, hmono, ⟨m, hend⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun i ↦ f ⁻¹' interior (U i)) (fun i ↦ isOpen_interior.preimage hf)
      (fun i _ ↦ mem_iUnion.mpr ⟨i, mem_interior_iff_mem_nhds.mpr (hU i)⟩)
  -- Subdivision points may repeat. At parameter zero we must keep the prescribed value u.
  have step (n : ℕ) (hn : 0 < t n) (w : E) (hw : w ∈ T (f (t n))) :
      0 ≤ ⟪w - u, b - a⟫_ℝ := by
    induction n generalizing w with
    | zero => exact (lt_irrefl _ (ht ▸ hn)).elim
    | succ n ih =>
      have hle := hmono (Nat.le_succ n)
      rcases hle.eq_or_lt with he | hlt
      · rw [← he] at hn hw
        exact ih hn w hw
      obtain ⟨z, hz, hz'⟩ : ∃ z ∈ T (f (t n)), 0 ≤ ⟪z - u, b - a⟫_ℝ := by
        rcases (show 0 ≤ t n from (t n).property.1).eq_or_lt with he | hp
        · rw [← he]
          exact ⟨u, by simpa [f] using hu, by simp⟩
        obtain ⟨z, hz⟩ := hd (t n)
        exact ⟨z, hz, ih hp z hz⟩
      obtain ⟨i, hi⟩ := hcover n
      have H := hm i _ (interior_subset (hi (right_mem_Icc.mpr hle)))
        _ (interior_subset (hi (left_mem_Icc.mpr hle))) w hw z hz
      have he : f (t (n + 1)) - f (t n) = ((t (n + 1) : ℝ) - t n) • (b - a) := by
        simp only [f, AffineMap.lineMap_apply_module', add_sub_add_right_eq_sub, sub_smul]
      rw [he, real_inner_smul_right] at H
      rw [← sub_add_sub_cancel w z u, inner_add_left]
      exact add_nonneg (nonneg_of_mul_nonneg_right H (sub_pos.mpr hlt)) hz'
  have H := step m
  rw [hend m le_rfl] at H
  exact H zero_lt_one v (by simpa [f] using hv)

open Metric in
/-- The local step of [Mordukhovich 2018, Thm. 5.4]. A sufficiently large shift keeps
the segment in the region where restricting the graph does not change its normals. -/
theorem IsSemilocallyHypomonotoneOn.isSemilocallyMonotoneOn
    (hT : IsSemilocallyHypomonotoneOn T univ) (hc : IsClosed (graph T))
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) : IsSemilocallyMonotoneOn T univ := by
  intro x hx
  obtain ⟨U, hU, r, hr, h⟩ := hT x hx
  obtain ⟨δ, hd, hδ⟩ := nhds_basis_closedBall.mem_iff.mp hU
  obtain ⟨y, hy⟩ := hx.2
  let S := graph T ∩ Prod.fst ⁻¹' closedBall x δ
  have hS : IsClosed S := hc.inter (isClosed_closedBall.preimage continuous_fst)
  have hypo (p : E × E) (hp : p ∈ S) (q : E × E) (hq : q ∈ S) :=
    h p ⟨hp.1, hδ hp.2, trivial⟩ q ⟨hq.1, hδ hq.2, trivial⟩
  refine ⟨ball x (δ / 2), ball_mem_nhds _ (half_pos hd), ?_⟩
  intro a ha b hb u hu v hv
  let M := max ‖u - y‖ ‖v - y‖
  -- This ensures s * (δ / 2) + M < (s - r) * δ for both shifted endpoints.
  let s := 2 * r + 1 + 2 * M / δ
  have hM : 0 ≤ M := le_trans (norm_nonneg _) (le_max_left _ _)
  have hs : 0 < s := by unfold s; positivity
  have hrs : r + 1 ≤ s := by
    unfold s
    linarith [show 0 ≤ 2 * M / δ by positivity]
  have he := shiftSum_embedding hS hr hrs hypo
  let V := ball (shiftSum s (x, y)) ((s - r) * δ)
  have hlocal (p : E × E) (hp : p ∈ S) (hV : shiftSum s p ∈ V) :
      S =ᶠ[𝓝 p] graph T := by
    have H := shiftSum_lower (s := s) (hypo p hp (x, y) ⟨hy, mem_closedBall_self hd.le⟩)
    unfold V at hV
    rw [mem_ball, dist_eq_norm, ← map_sub] at hV
    have hi : p.1 ∈ ball x δ := by
      rw [mem_ball, dist_eq_norm]
      exact lt_of_mul_lt_mul_left (H.trans_lt hV) (by linarith : 0 ≤ s - r)
    filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds hi)]
      with q hq
    exact propext (and_iff_left (ball_subset_closedBall (show q.1 ∈ ball x δ from hq)))
  have inside {c w : E} (hcx : c ∈ ball x (δ / 2)) (hw : ‖w - y‖ ≤ M) :
      shiftSum s (c, w) ∈ V := by
    unfold V
    rw [mem_ball, dist_eq_norm, ← map_sub]
    apply lt_of_le_of_lt (norm_add_le (s • (c - x)) (w - y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    rw [mem_ball, dist_eq_norm] at hcx
    have heq : s * δ = (2 * r + 1) * δ + 2 * M := by
      unfold s
      rw [add_mul, div_mul_cancel₀ _ hd.ne']
    linarith [mul_lt_mul_of_pos_left hcx hs]
  have sub : ball x (δ / 2) ⊆ closedBall x δ :=
    (ball_subset_ball (half_le_self hd.le)).trans ball_subset_closedBall
  exact reflected_pair hs he hpos isOpen_ball hlocal
    ⟨(b, v), hv, sub hb⟩ ⟨(a, u), hu, sub ha⟩
    ((convex_ball _ _).segment_subset (inside hb (le_max_right _ _)) (inside ha (le_max_left _ _)))

/-- Semilocal regular coderivative criterion for maximal monotonicity on a nonempty
closed graph with convex domain [Mordukhovich 2018, Thm. 5.4, pp. 196–198]. -/
theorem isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_regularCoderiv
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsMaximalMonotoneOp T ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        0 ≤ ⟪z, w⟫_ℝ := by
  rw [isMaximalMonotoneOp_iff_regularCoderiv hc hne]
  refine ⟨fun ⟨h, hp⟩ ↦ ⟨h.isSemilocallyHypomonotoneOn _, hp⟩, ?_⟩
  rintro ⟨h, hp⟩
  exact ⟨((h.isSemilocallyMonotoneOn hc hp).isMonotoneOp hd).isHypomonotoneOp, hp⟩

omit [FiniteDimensional ℝ E] in
/-- Semilocal monotonicity implies semilocal hypomonotonicity. -/
theorem IsSemilocallyMonotoneOn.isSemilocallyHypomonotoneOn {s : Set E}
    (h : IsSemilocallyMonotoneOn T s) : IsSemilocallyHypomonotoneOn T s := by
  intro x hx
  obtain ⟨U, hU, hm⟩ := h x hx
  refine ⟨U, hU, 1, one_pos, ?_⟩
  intro p hp q hq
  exact (neg_nonpos.mpr (by positivity)).trans (hm _ hp.2.1 _ hq.2.1 _ hp.1 _ hq.1)

/-! ### A nonconvex domain with convex closure [Mordukhovich 2018, Example 5.5, p. 199] -/

/-- The negative reciprocal, with empty value at zero. -/
def negReciprocal (x : ℝ) : Set ℝ := {y | x * y = -1}

namespace negReciprocal

/-- Each nonzero input has a unique value. -/
theorem apply_of_ne_zero {x : ℝ} (hx : x ≠ 0) : negReciprocal x = {-x⁻¹} := by
  ext y
  rw [mem_singleton_iff, ← mul_right_inj' hx, mul_neg, mul_inv_cancel₀ hx]
  rfl

/-- The graph is the closed level set `xy = -1`. -/
theorem isClosed_graph : IsClosed (graph negReciprocal) :=
  isClosed_eq (continuous_fst.mul continuous_snd) continuous_const

/-- The domain is the punctured line. -/
theorem dom_eq : dom negReciprocal = {0}ᶜ := by
  ext x
  change (negReciprocal x).Nonempty ↔ x ≠ 0
  by_cases hx : x = 0
  · simp [hx, negReciprocal]
  · simp [apply_of_ne_zero hx, hx]

/-- The midpoint of the two inputs `-1` and `1` is missing. -/
theorem not_convex_dom : ¬ Convex ℝ (dom negReciprocal) := by
  rw [dom_eq]
  intro h
  have H := h.midpoint_mem (x := -1) (y := 1) (by simp) (by simp)
  simp [midpoint_eq_smul_add] at H

/-- The closure of the domain is the whole real line. -/
theorem closure_dom : closure (dom negReciprocal) = univ := by
  rw [dom_eq, closure_compl_singleton]

/-- On either open half-line the monotonicity pairing is nonnegative. -/
theorem semilocallyMonotone : IsSemilocallyMonotoneOn negReciprocal univ := by
  intro x hx
  rw [dom_eq] at hx
  have hx0 : x ≠ 0 := hx.2
  obtain ⟨U, hU, hsign⟩ : ∃ U ∈ 𝓝 x, ∀ a ∈ U, ∀ b ∈ U, 0 < a * b := by
    rcases hx0.lt_or_gt with h | h
    · exact ⟨Iio 0, Iio_mem_nhds h, fun _ ha _ hb ↦ mul_pos_of_neg_of_neg ha hb⟩
    · exact ⟨Ioi 0, Ioi_mem_nhds h, fun _ ha _ hb ↦ mul_pos ha hb⟩
  refine ⟨U, hU, ?_⟩
  intro a ha b hb u hu v hv
  change a * u = -1 at hu
  change b * v = -1 at hv
  rw [Real.inner_apply]
  apply nonneg_of_mul_nonneg_right _ (hsign a ha b hb)
  have he : a * b * ((u - v) * (a - b)) = (a - b) ^ 2 := by
    linear_combination b * (a - b) * hu - a * (a - b) * hv
  rw [he]
  exact sq_nonneg _

/-- The derivative `1 / x²` gives the positive-semidefiniteness condition (5.2). -/
theorem inner_nonneg_of_mem_regularCoderiv (x y z w : ℝ)
    (hz : toDual ℝ ℝ z ∈ regularCoderiv negReciprocal x y (toDual ℝ ℝ w)) :
    0 ≤ ⟪z, w⟫_ℝ := by
  have hy : y ∈ negReciprocal x := hz.1
  have hx : x ≠ 0 := by
    rintro rfl
    simp [negReciprocal] at hy
  rw [apply_of_ne_zero hx, mem_singleton_iff] at hy
  subst y
  have he : ∀ᶠ t in 𝓝 x, negReciprocal t = {-t⁻¹} :=
    (eventually_ne_nhds hx).mono fun _ ht ↦ apply_of_ne_zero ht
  rw [regularCoderiv_congr he,
    regularCoderiv_of_hasFDerivAt (f := fun t : ℝ ↦ -t⁻¹)
      (hasDerivAt_inv hx).neg.hasFDerivAt, mem_singleton_iff] at hz
  change 0 ≤ (toDual ℝ ℝ z) w
  rw [hz, ContinuousLinearMap.comp_apply, toDual_apply_apply, Real.inner_apply]
  change 0 ≤ w * (w * -(-(x ^ 2)⁻¹))
  rw [neg_neg, ← mul_assoc, ← sq]
  positivity

/-- Across the two branches the monotonicity inequality fails. -/
theorem not_isMonotoneOp : ¬ IsMonotoneOp negReciprocal := by
  intro h
  have H := h 1 (-1) (-1) (by norm_num [negReciprocal]) 1 (by norm_num [negReciprocal])
  norm_num [Real.inner_apply] at H

end negReciprocal

/-! ### Limiting coderivative criteria [Mordukhovich 2018, Thm. 5.6, pp. 199–200] -/

/-- The uniform lower bound of Corollary 5.9 passes to the limiting coderivative. -/
theorem regularCoderiv_inner_ge_iff_coderiv (κ : ℝ) :
    (∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ) ↔
    (∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) →
      κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ) := by
  refine ⟨?_, fun h x y z w hz ↦ h x y z w (regularCoderiv_subset_coderiv hz)⟩
  intro h x y z w hz
  have hp : (x, y) ∈ graph T := hz.1
  rw [coderiv_eq_outerLimit hp] at hz
  obtain ⟨q, u, hq, hu, hm⟩ := hz
  have hz' := ((toDual ℝ E).symm.continuous.tendsto _).comp hu
  have hw' := ((toDual ℝ E).symm.continuous.tendsto _).comp (tendsto_snd.comp hq)
  rw [LinearIsometryEquiv.symm_apply_apply] at hz' hw'
  apply le_of_tendsto_of_tendsto ((hw'.norm.pow 2).const_mul κ) (hz'.inner hw')
  refine Eventually.of_forall fun k ↦ h (q k).1.1 (q k).1.2 _ _ ?_
  simpa [Function.comp_def] using hm k

/-- Positive semidefiniteness everywhere on the graph is equivalent for the regular
and limiting coderivatives [Mordukhovich 2018, (5.2) and (5.11)]. -/
theorem regularCoderiv_inner_nonneg_iff_coderiv :
    (∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) → 0 ≤ ⟪z, w⟫_ℝ) ↔
    (∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) → 0 ≤ ⟪z, w⟫_ℝ) := by
  simpa using (regularCoderiv_inner_ge_iff_coderiv (T := T) 0)

/-- Global limiting coderivative criterion [Mordukhovich 2018, Thm. 5.6]. -/
theorem isMaximalMonotoneOp_iff_coderiv (hc : IsClosed (graph T))
    (hne : (graph T).Nonempty) :
    IsMaximalMonotoneOp T ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) → 0 ≤ ⟪z, w⟫_ℝ := by
  rw [isMaximalMonotoneOp_iff_regularCoderiv hc hne, regularCoderiv_inner_nonneg_iff_coderiv]

/-- Semilocal limiting coderivative criterion on a convex domain
[Mordukhovich 2018, Thm. 5.6]. -/
theorem isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsMaximalMonotoneOp T ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) → 0 ≤ ⟪z, w⟫_ℝ := by
  rw [isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_regularCoderiv hc hne hd,
    regularCoderiv_inner_nonneg_iff_coderiv]

/-! ### Preservation under addition (an application of Remark 5.7) -/

open scoped Pointwise

variable {S : E → Set E}

omit [FiniteDimensional ℝ E] in
/-- The graph of a maximal monotone operator is closed. -/
theorem IsMaximalMonotoneOp.isClosed_graph (h : IsMaximalMonotoneOp T) :
    IsClosed (graph T) := by
  refine isClosed_of_closure_subset fun p hp ↦ h.2 p.1 p.2 ?_
  intro x y hy
  have hc : IsClosed {q : E × E | 0 ≤ ⟪q.2 - y, q.1 - x⟫_ℝ} :=
    isClosed_le continuous_const ((continuous_snd.sub continuous_const).inner
      (continuous_fst.sub continuous_const))
  exact closure_minimal (fun q hq ↦ h.1 q.1 x q.2 hq y hy) hc hp

omit [FiniteDimensional ℝ E] in
/-- The pointwise sum of monotone operators is monotone. -/
theorem IsMonotoneOp.add (hS : IsMonotoneOp S) (hT : IsMonotoneOp T) :
    IsMonotoneOp (fun x ↦ S x + T x) := by
  intro x y a ha b hb
  obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_add.mp ha
  obtain ⟨w, hw, z, hz, rfl⟩ := Set.mem_add.mp hb
  rw [add_sub_add_comm, inner_add_left]
  exact add_nonneg (hS x y u hu w hw) (hT x y v hv z hz)

/-- An application of [Mordukhovich 2018, Remark 5.7, p. 200] to addition.
For a nonempty closed sum graph, local boundedness of the decompositions and
qualification (3.22) allow the sum rule (Thm. 3.9(ii)) to transfer (5.11). -/
theorem IsMaximalMonotoneOp.add (hS : IsMaximalMonotoneOp S) (hT : IsMaximalMonotoneOp T)
    (hc : IsClosed (graph fun x ↦ S x + T x)) (hne : (graph fun x ↦ S x + T x).Nonempty)
    (hb : ∀ p ∈ graph (fun x ↦ S x + T x), LocallyBoundedAt (sumAuxMap S T) p)
    (hq : ∀ x a b, a ∈ S x → b ∈ T x →
      ∀ u ∈ coderiv S x a 0, -u ∈ coderiv T x b 0 → u = 0) :
    IsMaximalMonotoneOp (fun x ↦ S x + T x) := by
  refine (isMaximalMonotoneOp_iff_coderiv hc hne).mpr
    ⟨(hS.1.add hT.1).isHypomonotoneOp, ?_⟩
  intro x y z w hz
  obtain ⟨p, -, hsum⟩ := mem_iUnion₂.mp (coderiv_add_subset_iUnion
    hS.isClosed_graph hT.isClosed_graph (hb (x, y) hz.1)
    (fun s hs ↦ hq x s.1 s.2 hs.1 hs.2.1) _ hz)
  obtain ⟨u, hu, v, hv, he⟩ := Set.mem_add.mp hsum
  obtain ⟨a, rfl⟩ := (toDual ℝ E).surjective u
  obtain ⟨b, rfl⟩ := (toDual ℝ E).surjective v
  have hab : a + b = z := (toDual ℝ E).injective (by rw [map_add, he])
  rw [← hab, inner_add_left]
  have posS := ((isMaximalMonotoneOp_iff_coderiv hS.isClosed_graph hS.graph_nonempty).mp hS).2
  have posT := ((isMaximalMonotoneOp_iff_coderiv hT.isClosed_graph hT.graph_nonempty).mp hT).2
  exact add_nonneg (posS x p.1 a w hu) (posT x p.2 b w hv)

/-! ### Hypomonotonicity is essential [Mordukhovich 2018, Example 5.8, p. 200] -/

/-- The interval-valued mapping `x ↦ ηx + [0,1]` of Example 5.8. -/
def affineStrip (η x : ℝ) : Set ℝ := Icc (η * x) (η * x + 1)

namespace affineStrip

variable {η : ℝ}

/-- The lower endpoint belongs to the value at every input. -/
theorem dom_eq (η : ℝ) : dom (affineStrip η) = univ := by
  exact eq_univ_of_forall fun x ↦ ⟨η * x, le_rfl, by linarith⟩

/-- The strip is closed. -/
theorem isClosed_graph (η : ℝ) : IsClosed (graph (affineStrip η)) :=
  (isClosed_le (continuous_const.mul continuous_fst) continuous_snd).inter
    (isClosed_le continuous_snd ((continuous_const.mul continuous_fst).add continuous_const))

/-- The graph is convex, so both coderivatives coincide. -/
theorem convex_graph (η : ℝ) : Convex ℝ (graph (affineStrip η)) := by
  intro p hp q hq a b ha hb hab
  change η * p.1 ≤ p.2 ∧ p.2 ≤ η * p.1 + 1 at hp
  change η * q.1 ≤ q.2 ∧ q.2 ≤ η * q.1 + 1 at hq
  change η * (a * p.1 + b * q.1) ≤ a * p.2 + b * q.2 ∧
    a * p.2 + b * q.2 ≤ η * (a * p.1 + b * q.1) + 1
  constructor
  · linear_combination a * hp.1 + b * hq.1
  · linear_combination a * hp.2 + b * hq.2 + hab

/-- The regular and limiting coderivatives agree on the strip. -/
theorem coderiv_eq_regularCoderiv (η x y : ℝ) (w : StrongDual ℝ ℝ) :
    coderiv (affineStrip η) x y w = regularCoderiv (affineStrip η) x y w :=
  coderiv_eq_regularCoderiv_of_convex (convex_graph η) w

/-- The only possible output is `ηw`. Positive inputs require the lower edge,
negative inputs the upper edge, and zero is allowed everywhere on the strip. -/
theorem mem_coderiv_iff {x y z w : ℝ} :
    toDual ℝ ℝ z ∈ coderiv (affineStrip η) x y (toDual ℝ ℝ w) ↔
      y ∈ affineStrip η x ∧ z = η * w ∧
        (w = 0 ∨ (0 < w ∧ y = η * x) ∨ (w < 0 ∧ y = η * x + 1)) := by
  by_cases hy : y ∈ affineStrip η x
  · rw [mem_coderiv_of_convex (convex_graph η) hy, and_iff_right hy]
    simp only [toDual_apply_apply, Real.inner_apply]
    change η * x ≤ y ∧ y ≤ η * x + 1 at hy
    constructor
    · intro h
      have hz : z = η * w := by
        have h₁ := h (x + 1) (y + η) ⟨by linarith, by linarith⟩
        have h₂ := h (x - 1) (y - η) ⟨by linarith, by linarith⟩
        linarith
      refine ⟨hz, ?_⟩
      rcases lt_trichotomy w 0 with hw | hw | hw
      · right; right
        refine ⟨hw, hy.2.antisymm ?_⟩
        have H := h x (η * x + 1) ⟨by linarith, le_rfl⟩
        exact le_of_mul_le_mul_left (by linarith) (neg_pos.mpr hw)
      · exact Or.inl hw
      · right; left
        refine ⟨hw, le_antisymm ?_ hy.1⟩
        have H := h x (η * x) ⟨le_rfl, by linarith⟩
        exact le_of_mul_le_mul_left (by linarith) hw
    · rintro ⟨rfl, hw⟩ a b ⟨hl, hu⟩
      rcases hw with rfl | ⟨hw, rfl⟩ | ⟨hw, rfl⟩
      · simp
      · linarith [mul_le_mul_of_nonneg_left hl hw.le]
      · linarith [mul_le_mul_of_nonpos_left hu hw.le]
  · exact iff_of_false (fun h ↦ hy h.1) (fun h ↦ hy h.1)

/-- The limiting coderivative satisfies (5.11) for nonnegative slope. -/
theorem inner_nonneg_of_mem_coderiv (hη : 0 ≤ η) (x y z w : ℝ)
    (hz : toDual ℝ ℝ z ∈ coderiv (affineStrip η) x y (toDual ℝ ℝ w)) :
    0 ≤ ⟪z, w⟫_ℝ := by
  rw [Real.inner_apply, (mem_coderiv_iff.mp hz).2.1, mul_assoc, ← sq]
  positivity

/-- Even around zero, opposite edges violate every hypomonotonicity bound. -/
theorem not_semilocallyHypomonotoneOn (η : ℝ) :
    ¬ IsSemilocallyHypomonotoneOn (affineStrip η) univ := by
  intro h
  obtain ⟨U, hU, r, _, hr⟩ := h 0 ⟨trivial, by simp [dom_eq]⟩
  have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, (η + r) * t < 1 :=
    ((continuous_const.mul continuous_id).continuousWithinAt).eventually
      (gt_mem_nhds (by simp))
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ U ∧ 0 < t := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hU, self_mem_nhdsWithin] with t h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨t, hlt, hmem, hp⟩ := (ht.and hu).exists
  have H := hr (t, η * t) ⟨⟨le_rfl, by linarith⟩, hmem, trivial⟩
    (0, 1) ⟨by simp [mem_graph_iff, affineStrip], mem_of_mem_nhds hU, trivial⟩
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, Real.inner_apply] at H
  exact (mul_lt_mul_of_pos_right hlt hp).not_ge (by linarith)

/-- Failure of semilocal hypomonotonicity rules out global hypomonotonicity. -/
theorem not_isHypomonotoneOp (η : ℝ) : ¬ IsHypomonotoneOp (affineStrip η) :=
  fun h ↦ not_semilocallyHypomonotoneOn η (h.isSemilocallyHypomonotoneOn _)

/-- In particular, the strip is not monotone. -/
theorem not_isMonotoneOp (η : ℝ) : ¬ IsMonotoneOp (affineStrip η) :=
  fun h ↦ not_isHypomonotoneOp η h.isHypomonotoneOp

end affineStrip

/-! ### Strong global maximal monotonicity [Mordukhovich 2018, Cor. 5.9, p. 201] -/

/-- The shifted operator `T - κI`. -/
def subIdOp (T : E → Set E) (κ : ℝ) (x : E) : Set E :=
  (fun y ↦ (-κ) • x + y) '' T x

/-- Strong global maximal monotonicity with modulus `κ` [Mordukhovich 2018, p. 201]. -/
def IsStronglyMaximalMonotoneOp (T : E → Set E) (κ : ℝ) : Prop :=
  0 < κ ∧ IsMaximalMonotoneOp T ∧ IsMonotoneOp (subIdOp T κ)

variable {κ : ℝ}

omit [FiniteDimensional ℝ E] in
/-- Moving the shift to the output recovers membership in the original operator. -/
theorem mem_subIdOp_iff {x y : E} : y ∈ subIdOp T κ x ↔ y + κ • x ∈ T x := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    simpa [neg_smul, add_comm, add_left_comm, add_assoc] using hv
  · exact fun h ↦ ⟨_, h, by rw [neg_smul]; abel⟩

omit [FiniteDimensional ℝ E] in
private theorem subIdOp_pair (x y u v : E) (κ : ℝ) :
    ⟪(-κ) • x + u - ((-κ) • y + v), x - y⟫_ℝ =
      ⟪u - v, x - y⟫_ℝ - κ * ‖x - y‖ ^ 2 := by
  rw [add_sub_add_comm, ← smul_sub, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

/-- Minty's shift characterization of strong maximal monotonicity. -/
theorem isStronglyMaximalMonotoneOp_iff_subIdOp (hk : 0 < κ) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsMaximalMonotoneOp (subIdOp T κ) := by
  constructor
  · rintro ⟨-, hT, hs⟩
    refine ⟨hs, fun x y hxy ↦ mem_subIdOp_iff.mpr (hT.2 _ _ ?_)⟩
    intro u v hv
    have H := hxy u _ ⟨v, hv, rfl⟩
    rw [show y = (-κ) • x + (y + κ • x) by rw [neg_smul]; abel, subIdOp_pair] at H
    exact le_trans (by positivity : 0 ≤ κ * ‖x - u‖ ^ 2) (sub_nonneg.mp H)
  · intro hs
    refine ⟨hk, isMaximalMonotoneOp_iff.mpr ⟨?_, ?_⟩, hs.1⟩
    · intro x y u hu v hv
      have H := hs.1 x y _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩
      rw [subIdOp_pair] at H
      exact le_trans (by positivity : 0 ≤ κ * ‖x - y‖ ^ 2) (sub_nonneg.mp H)
    · intro u
      have ha : 0 < κ + 1 := by positivity
      obtain ⟨x, y, hy, he⟩ := (hs.smul (inv_pos.mpr ha)).exists_sub_mem ((κ + 1)⁻¹ • u)
      have eq := congrArg (fun z : E ↦ (κ + 1) • z) he
      simp only [smul_sub, smul_inv_smul₀ ha.ne', add_smul, one_smul] at eq
      rw [mem_subIdOp_iff, eq] at hy
      rw [show u - (κ • x + x) + κ • x = u - x by abel] at hy
      exact ⟨x, hy⟩

/-- The linear perturbation rule for the limiting coderivative of `T - κI`. -/
theorem mem_coderiv_subIdOp_iff {x y z w : E} :
    toDual ℝ E z ∈ coderiv (subIdOp T κ) x ((-κ) • x + y) (toDual ℝ E w) ↔
      toDual ℝ E (z + κ • w) ∈ coderiv T x y (toDual ℝ E w) := by
  let A := (-κ) • ContinuousLinearMap.id ℝ E
  have he : toDual ℝ E z - (toDual ℝ E w).comp A = toDual ℝ E (z + κ • w) := by
    apply ContinuousLinearMap.ext
    intro u
    change ⟪z, u⟫_ℝ - ⟪w, (-κ) • u⟫_ℝ = ⟪z + κ • w, u⟫_ℝ
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [← he]
  exact mem_coderiv_add_iff (F₁ := A) (D := fun _ ↦ A) (F₂ := T)
    (Eventually.of_forall fun _ ↦ A.hasStrictFDerivAt) continuousAt_const

/-- Global limiting coderivative criterion [Mordukhovich 2018, Cor. 5.9(i) ↔ (iii)]. -/
theorem isStronglyMaximalMonotoneOp_iff_coderiv (hk : 0 < κ)
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
  have hcs : IsClosed (graph (subIdOp T κ)) := by
    have he : graph (subIdOp T κ) = (fun p : E × E ↦ (p.1, p.2 + κ • p.1)) ⁻¹' graph T := by
      ext p
      exact mem_subIdOp_iff
    rw [he]
    exact hc.preimage (by fun_prop)
  have hnes : (graph (subIdOp T κ)).Nonempty := by
    obtain ⟨⟨x, y⟩, h⟩ := hne
    exact ⟨(x, (-κ) • x + y), y, h, rfl⟩
  have hs := (isStronglyMaximalMonotoneOp_iff_subIdOp hk).trans
    (isMaximalMonotoneOp_iff_coderiv hcs hnes)
  constructor
  · intro h
    refine ⟨h.2.1.1.isHypomonotoneOp, fun x y z w hz ↦ ?_⟩
    have H := (hs.mp h).2 x ((-κ) • x + y) (z - κ • w) w
      (mem_coderiv_subIdOp_iff.mpr (by rwa [sub_add_cancel]))
    rwa [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, sub_nonneg] at H
  · rintro ⟨⟨r, hr, h⟩, hp⟩
    apply hs.mpr
    constructor
    · refine ⟨r + κ, by positivity, ?_⟩
      rintro ⟨x, a⟩ ⟨ha, -⟩ ⟨y, b⟩ ⟨hb, -⟩
      obtain ⟨u, hu, rfl⟩ : a ∈ subIdOp T κ x := ha
      obtain ⟨v, hv, rfl⟩ : b ∈ subIdOp T κ y := hb
      have H := h (x, u) ⟨hu, trivial⟩ (y, v) ⟨hv, trivial⟩
      dsimp only at H ⊢
      rw [subIdOp_pair]
      linarith
    · intro x y z w hz
      obtain ⟨v, _, rfl⟩ : y ∈ subIdOp T κ x := hz.1
      have H := hp x v _ w (mem_coderiv_subIdOp_iff.mp hz)
      rwa [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
        le_add_iff_nonneg_left] at H

/-- Global regular coderivative criterion [Mordukhovich 2018, Cor. 5.9(i) ↔ (ii)]. -/
theorem isStronglyMaximalMonotoneOp_iff_regularCoderiv (hk : 0 < κ)
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsHypomonotoneOp T ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
  rw [isStronglyMaximalMonotoneOp_iff_coderiv hk hc hne, regularCoderiv_inner_ge_iff_coderiv]

/-- Semilocal limiting coderivative criterion on a convex domain [Mordukhovich 2018, Cor. 5.9]. -/
theorem isStronglyMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv
    (hk : 0 < κ) (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ coderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
  rw [isStronglyMaximalMonotoneOp_iff_coderiv hk hc hne]
  refine ⟨fun ⟨h, hp⟩ ↦ ⟨h.isSemilocallyHypomonotoneOn _, hp⟩, ?_⟩
  rintro ⟨h, hp⟩
  have hm := (isMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv hc hne hd).mpr
    ⟨h, fun x y z w hz ↦ le_trans (by positivity) (hp x y z w hz)⟩
  exact ⟨hm.1.isHypomonotoneOp, hp⟩

/-- Semilocal regular coderivative criterion on a convex domain [Mordukhovich 2018, Cor. 5.9]. -/
theorem isStronglyMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_regularCoderiv
    (hk : 0 < κ) (hc : IsClosed (graph T)) (hne : (graph T).Nonempty) (hd : Convex ℝ (dom T)) :
    IsStronglyMaximalMonotoneOp T κ ↔ IsSemilocallyHypomonotoneOn T univ ∧
      ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
        κ * ‖w‖ ^ 2 ≤ ⟪z, w⟫_ℝ := by
  rw [isStronglyMaximalMonotoneOp_iff_semilocallyHypomonotoneOn_coderiv hk hc hne hd,
    regularCoderiv_inner_ge_iff_coderiv]

end VariationalAnalysis

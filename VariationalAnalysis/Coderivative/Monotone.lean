/-
Copyright (c) 2026 David Villacís. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Villacís
-/
import VariationalAnalysis.SCD.Minty
import VariationalAnalysis.Subdifferential.MeanValueIneq

/-!
# Hypomonotonicity and the regular coderivative

[Mordukhovich 2018, §5.1.1, p. 192]. For the necessity in Theorem 5.2 we use Minty's
parametrization at a perturbation in the direction `z - w` and complete the square.

For sufficiency we apply the mean value inequality to scalarizations of `s • x - y` in
coordinates `s • x + y`, with `s = r + 1`. The bound gives both full range and nonexpansiveness
of this reflected map. Expanding squared norms then yields monotonicity at this single shift.
-/

open Filter Topology Set InnerProductSpace
open scoped InnerProductSpace

namespace VariationalAnalysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {T : E → Set E}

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
private theorem graph_scalar_bound (A : (E × E) →L[ℝ] E) (L : StrongDual ℝ (E × E))
    (ha : IsClosedEmbedding (fun p : graph T ↦ A p.val)) (C : ℝ)
    (hn : ∀ p ∈ graph T, ∀ v : StrongDual ℝ E,
      v.comp A - L ∈ regularNormalCone (graph T) p → ‖v‖ ≤ C)
    (p : graph T) (b : E) :
    ∃ q : graph T, A q.val = b ∧ L q.val - L p.val ≤ C * ‖b - A p.val‖ := by
  classical
  let f : graph T → E := fun q ↦ A q.val
  let φ : E → EReal := fun y ↦ if h : y ∈ range f then ↑(L h.choose.val) else ⊤
  have he (q : graph T) : φ (A q.val) = ↑(L q.val) := by
    have h : A q.val ∈ range f := ⟨q, rfl⟩
    unfold φ
    rw [dif_pos h, show h.choose = q from ha.injective h.choose_spec]
  have hl : LowerSemicontinuous φ := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc : c = ⊤
    · simp [hc]
    have eq : φ ⁻¹' Iic c = f '' {q : graph T | (L q.val : EReal) ≤ c} := by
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
  obtain ⟨_, _, x, v, -, hv, H⟩ := mean_value_ineq (b := b) (he p)
    (fun _ _ ↦ Eventually.of_forall hl) (fun y _ ↦ hb y)
  have bound : φ b - ↑(L p.val) ≤ ↑(C * ‖b - A p.val‖) := by
    by_contra! h
    obtain ⟨M, hM, hM'⟩ := EReal.lt_iff_exists_real_btwn.mp h
    obtain ⟨k, hk⟩ := (H M hM').exists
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
      apply hn q.val q.property
      rw [mem_regularNormalCone_iff_exists_localMax q.property]
      refine ⟨fun u ↦ ψ (A u) - L u, (hd.comp q.val A.hasFDerivAt).sub L.hasFDerivAt, ?_⟩
      filter_upwards [self_mem_nhdsWithin,
        (A.continuous.continuousWithinAt (x := q.val) (s := graph T)).eventually hle]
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

private theorem shiftSum_embedding (hc : IsClosed (graph T)) {r : ℝ} (hr : 0 < r)
    (h : ∀ p ∈ graph T, ∀ q ∈ graph T,
      -(r * ‖p.1 - q.1‖ ^ 2) ≤ ⟪p.2 - q.2, p.1 - q.1⟫_ℝ) :
    IsClosedEmbedding (fun p : graph T ↦ shiftSum (r + 1) p.val) := by
  have : IsClosed (graph T) := hc
  suffices AntilipschitzWith ⟨r + 2, by positivity⟩
      (fun p : graph T ↦ shiftSum (r + 1) p.val) from
    this.isClosedEmbedding ((shiftSum (E := E) (r + 1)).uniformContinuous.comp
      uniformContinuous_subtype_val)
  apply AntilipschitzWith.of_le_mul_dist
  intro p q
  rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm, ← map_sub]
  let a := p.val.1 - q.val.1
  let b := p.val.2 - q.val.2
  let d := (r + 1) • a + b
  have ha : ‖a‖ ≤ ‖d‖ := by
    apply norm_le_of_sq_le_inner
    dsimp only [d]
    rw [real_inner_comm, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have H : -(r * ‖a‖ ^ 2) ≤ ⟪b, a⟫_ℝ := h _ p.property _ q.property
    linarith
  change max ‖a‖ ‖b‖ ≤ (r + 2) * ‖d‖
  have hb := norm_sub_le d ((r + 1) • a)
  rw [show d - (r + 1) • a = b by unfold d; abel, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < r + 1)] at hb
  exact max_le (by nlinarith [norm_nonneg d]) (by nlinarith)

/-- In reflected coordinates (5.2) bounds each scalar subgradient by the norm
of the scalarizing vector. -/
private theorem reflected_bound {s : ℝ} (hs : 0 < s)
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) (z : E) (p : E × E) (_hp : p ∈ graph T) (v : StrongDual ℝ E)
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

/-- Sufficiency in [Mordukhovich 2018, Thm. 5.2]. The nonempty graph assumption
is used on p. 195 and is necessary since (5.2) holds vacuously for the empty graph. -/
theorem IsHypomonotoneOp.isMaximalMonotoneOp (hT : IsHypomonotoneOp T)
    (hc : IsClosed (graph T)) (hne : (graph T).Nonempty)
    (hpos : ∀ x y z w : E, toDual ℝ E z ∈ regularCoderiv T x y (toDual ℝ E w) →
      0 ≤ ⟪z, w⟫_ℝ) : IsMaximalMonotoneOp T := by
  obtain ⟨r, hr, h⟩ := hT
  let s := r + 1
  have hs : 0 < s := by unfold s; positivity
  have ha := shiftSum_embedding hc hr (fun p hp q hq ↦ h p ⟨hp, trivial⟩ q ⟨hq, trivial⟩)
  have bound (z : E) := graph_scalar_bound (T := T) (shiftSum s)
    ((toDual ℝ E z).comp (shiftDiff s)) ha ‖z‖ (reflected_bound hs hpos z)
  constructor
  · intro x u y hy v hv
    let p : graph T := ⟨(u, v), hv⟩
    let q : graph T := ⟨(x, y), hy⟩
    let z := shiftDiff s q.val - shiftDiff s p.val
    obtain ⟨q', he, hb⟩ := bound z p (shiftSum s q.val)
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
    change ‖s • (x - u) - (y - v)‖ ^ 2 ≤ ‖s • (x - u) + (y - v)‖ ^ 2 at H
    rw [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_left, real_inner_comm] at H
    apply nonneg_of_mul_nonneg_right _ hs
    linarith
  · intro x y hxy
    obtain ⟨p, hp⟩ := hne
    obtain ⟨⟨⟨u, v⟩, huv⟩, he, -⟩ := bound 0 ⟨p, hp⟩ (s • x + y)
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

end VariationalAnalysis

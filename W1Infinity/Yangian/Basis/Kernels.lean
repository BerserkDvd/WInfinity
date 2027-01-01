module

public import W1Infinity.Yangian.Basis.Finite
public import W1Infinity.Yangian.Restriction.HighestProjection

/-!
# Faithfulness on bounded vectors in a generic highest weight module

The level is an independent scalar. The annihilator of the vectors of
each fixed bound is exactly the corresponding lowering ideal.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.FiniteTest

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted
open W1Infinity.Yangian.Shifted.PBW

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b

local notation "G" => Presented ℚ 1
local notation "R" => Polynomial (P)

local notation "I" => ℕ × ℤ

variable {K M : Type*} [Field K] [Algebra ℚ K] [Algebra (R) K] [AddCommGroup M] [Module K M]
  {t q : K}

local notation "g" => RingHom.comp (algebraMap (R) K) (Polynomial.C : P →+* R)

variable (hs : ((algebraMap (R) K).comp (Polynomial.C : P →+* R)) (s) = t)
  (hp : ((algebraMap (R) K).comp (Polynomial.C : P →+* R)) (p) = q)
  (ρ : AffineYangian t q →ₐ[K] Module.End K M)
  (hc : ρ (psi t q 0) = algebraMap K _ (-algebraMap (R) K Polynomial.X))

local notation "F" => AffineYangian.specialize (g) hs hp
local notation "A" => RingHom.comp (RingHom.comp (AlgHom.toRingHom ρ) (F))
  (AlgHom.toRingHom fromGluing)

omit [Algebra ℚ K] in
include hc in
private theorem scalar_action (r : R) (x : G) (v : M) :
    (A) (r • x) v = algebraMap (R) K r • (A) x v := by
  have base : (A).comp (algebraMap (R) (G)) =
      (algebraMap K (Module.End K M)).comp (algebraMap (R) K) := by
    apply Polynomial.ringHom_ext
    · intro z
      rw [RingHom.comp_apply, central_C]
      change ρ ((F) (fromGluing _)) = _
      rw [AlgHom.commutes, specialize_scalar, AlgHom.commutes]
      rfl
    · rw [RingHom.comp_apply, central_X]
      change ρ ((F) (fromGluing _)) = _
      rw [fromGluing_central, map_neg, specialize_psi, map_neg, hc, map_neg, neg_neg]
      rfl
  have e : (A) (algebraMap (R) (G) r) = algebraMap K _ (algebraMap (R) K r) :=
    DFunLike.congr_fun base r
  rw [Algebra.smul_def, map_mul, e, mul_apply_eq_comp, Algebra.algebraMap_eq_smul_one, LinearMap.smul_apply]
  rfl

/-- Operators vanishing on all vectors killed by the given lowering ideal. -/
def kernelAt (d : ℕ) : Submodule (R) (G) where
  carrier := {x | ∀ v : M, lowerIdeal t q d ≤ vectorIdeal ρ v → (A) x v = 0}
  add_mem' := by
    intro x y hx hy v hv
    rw [map_add, LinearMap.add_apply, hx v hv, hy v hv, add_zero]
  zero_mem' := by intro v _; rw [map_zero]; rfl
  smul_mem' := by intro r x hx v hv; rw [scalar_action hs hp ρ hc, hx v hv, smul_zero]

local notation "N" => kernelAt hs hp ρ hc

omit [Algebra ℚ K] in
private theorem sub_kernel (d : ℕ) : target d ≤ (N) d := by
  intro x hx v hv
  exact hv (specialize_lowerIdeal (g) hs hp d ((mem_target d x).mp hx))

/-- Compatibility of the kernels in the finite quotients. -/
theorem compatible_kernel : Compatible (N) := by
  intro d u j h x hx v hv
  have hv' : lowerIdeal t q d ≤ vectorIdeal ρ v := (lowerIdeal_anti _ _ (Nat.sub_le _ _)).trans hv
  have hw : lowerIdeal t q d ≤ vectorIdeal ρ (ρ (current t q u j) v) := by
    intro y hy
    change ρ y _ = 0
    rw [← mul_apply_eq_comp, ← map_mul]
    apply hv
    apply (current_charge t q u j).right_mul
    rwa [Nat.sub_add_cancel h]
  have e : (A) ((leads_current u j).val) = ρ (current t q u j) := by
    change ρ ((F) (fromGluing (leads_current u j).val)) = _
    rw [Leads.image, specialize_current]
  rw [Ring.lie_def, map_sub, map_mul, map_mul, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, e, hx v hv', map_zero, hx _ hw, sub_zero]

private theorem sort_normal (l : List (I)) : ∃ m, m.Pairwise normalOrder ∧ l.Perm m :=
  ⟨(l : Multiset (I)).sort normalOrder, Multiset.pairwise_sort _ _,
    Multiset.coe_eq_coe.mp (Multiset.sort_eq _ _).symm⟩

private theorem action_word (l : List (I)) :
    (A) (alphabet.word l) = ρ (l.map (letter t q)).prod := by
  change ρ ((F) (fromGluing _)) = _
  simp only [compare_word, map_list_prod, List.map_map, Function.comp_def, specialize_letter]

variable [CharZero K] {z : (I) → K}
  (hz : LinearIndependent (R) (fun m : Multiset (I) => (m.map z).prod)) {v : M} (hv : v ≠ 0)
  (hf : ∀ j, ρ (f t q j) v = 0)
  (hw : ∀ k, ρ (diagonal t q k) v = z (k, k) • v)
  {μ : K} (hμ : ρ (ratHalf K • psi t q 2) v = μ • v)

include hz hv hf hw hμ

/-- The family of finite quotients separates the kernel. -/
theorem separates_kernel : Separates (N) := by
  obtain ⟨π, hπ, he⟩ := projection ρ hv hf (w := fun k => z (k, k)) hw hμ
  let τ : (G) →ₗ[R] K := {
    toFun := fun x => π ((A) x v)
    map_add' := by intros; rw [map_add, LinearMap.add_apply, map_add]
    map_smul' := by
      intro r x
      rw [scalar_action hs hp ρ hc, map_smul, RingHom.id_apply, smul_eq_mul, Algebra.smul_def] }
  have val : ∀ l : List (I), (∀ i ∈ l, energyIndex i = 0) →
      τ (alphabet.word l) = ((l : Multiset (I)).map z).prod := by
    intro l hl
    change π ((A) _ v) = _
    rw [action_word, he l hl, Multiset.map_coe, Multiset.prod_coe]
    apply congrArg List.prod
    apply List.map_congr_left
    rintro ⟨k, m⟩ hi
    have hk := hl _ hi
    change (k : ℤ) - m = 0 at hk
    rw [sub_eq_zero.mp hk]
  intro d hd l hl x hx c h
  apply normal_spans.diagonal sort_normal τ hz _ (val l hl) _ h
  · intro m hm
    rcases hπ m hm with e | e
    · left
      change π ((A) _ v) = _
      rw [action_word, e]
    · exact Or.inr (val m e)
  · change π ((A) _ v) = _
    rw [hx v ((lowerIdeal_anti _ _ hd).trans (highest_bound ρ hf)), map_zero]

/-- The bounded vectors detect every ordered monomial of smaller depth. -/
theorem kernel_span (d : ℕ) : (N) d = deepSpan d :=
  criterion_span (N) (sub_kernel hs hp ρ hc) (compatible_kernel hs hp ρ hc)
    (separates_kernel hs hp ρ hc hz hv hf hw hμ) d

/-- The annihilator on the generic highest module at cutoff d equals the lowering ideal. -/
theorem kernel_eq (d : ℕ) : (N) d = target d :=
  criterion (N) (sub_kernel hs hp ρ hc) (compatible_kernel hs hp ρ hc)
    (separates_kernel hs hp ρ hc hz hv hf hw hμ) d

end W1Infinity.YangianCharts.FiniteTest

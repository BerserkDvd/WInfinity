module

public import VertexAlgebraTools.Representations.SmallerHook
public import VertexAlgebraTools.Representations.TensorPowers
public import W1Infinity.BRST.LineOperators.LeadingTerms.LetterOperators
public import VertexAlgebraTools.Representations.TensorOperators

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.LinearCombination

/-!
# Equivariant maps to a representation with polynomial coefficients

Let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎`, `a ∈ I`
(`LineFree K n p`). The letters `y_a` transform under `𝔤𝔩(M|L)` as the basis vectors of the defining representation
`V`, and the letters `x_a` as the dual basis. Let `τ` be a representation that contains a representation `ρ₀` of
contravariant type `l`, and let `σ` be a representation of contravariant type `m`. This file constructs an equivariant
map from `σ` to `τ ⊗ F`. It is not zero, and this is still true after a restriction to a part of the indices.

* `lineOp_letterOp_y`, `lineOp_letterOp_x`: the letters `y_a` and `x_a` transform as the basis vectors of `V` and `V^*`.
* `exists_equivariant_family`: **let `e : I₀ → I` be an injective map such that the diagrams `l` and `m` belong to the
  hook for the index set `I₀`. There is an equivariant map `Φ` from `σ` to `τ ⊗ F` with the following property.** Let
  `j` be a basis vector of `σ` whose weights vanish for all indices `a ∉ e(I₀)`. Set the letters `x_a`, `y_a` with
  `a ∉ e(I₀)` equal to zero, and also the basis vectors of `τ` that have a nonzero weight for such an index `a`.
  **Then the image of the vector `Φ_j` is not zero.** There are such basis vectors `j`. For `I₀ = I` the theorem says
  that all vectors `Φ_j` are different from zero.

*Proof.* Up to a change of the parities `ρ₀` is isomorphic to the dual `Y^*` of a subrepresentation `Y` of the tensor
power `V^(⊗ |l|)`, and `σ` is isomorphic to a subrepresentation of the tensor power `(V^*)^(⊗ |m|)`
(`VertexAlgebraTools.Representations.TensorPowers`). For a tensor `u` in `V^(⊗ r)` there is an operator `y(u)` on
`τ ⊗ F`. It is linear in `u`, and for `u = e_{a_r} ⊗ ⋯ ⊗ e_{a_1}` it is the product `y_{a_r}₍₋ᵣ₎ ⋯ y_{a_1}₍₋₁₎`
(`powOp`). For a tensor `u` in `(V^*)^(⊗ r)` let `x(u)` be the same operator for the letters `x_a`. Let `e_j` be the
basis of `Y`. The vector `C = ∑_j y(e_j)(e_j^* ⊗ 1)` in `τ ⊗ F` is invariant, so `Φ(s) = x(s) C` is an equivariant map.

After the restriction of the index set `C` is the sum over the basis vectors `e_j` whose weights vanish for the
indices `a ∉ e(I₀)`. The restrictions of the vectors `e_j^* ⊗ 1` are linearly independent, and different products of
letters are linearly independent (`eq_zero_of_sum_powOp`). So the restriction of `C` is not zero. It does not contain
the letters `x_a`. So the restriction of `x(s) C` is not zero, if all weights of `s` for the indices `a ∉ e(I₀)`
vanish.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GlRep (TensorIndex hasWeight_iff hasWeight_single vectorRep zeroAction)
open scoped TensorProduct

universe u

/-! ### The letters as representations -/

section Letters

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J : Type*}
  (τ : GlRep K p J)

/-- The multiplication by the letters `y_a₍ₘ₎`. The letters `y_a` transform as the basis vectors of the defining
representation. -/
theorem lineOp_letterOp_y (x : I × I) (a : I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n τ x (letterOp τ (.inr (.inr a)) m z) =
      Parity.koszulSign K (p x.1 + p x.2) ((vectorRep K p).par a) • letterOp τ (.inr (.inr a)) m (lineOp n τ x z) +
        Finsupp.linearCombination K (fun c => letterOp τ (.inr (.inr c)) m z) ((vectorRep K p).act x a) := by
  rw [lineOp_letterOp]
  refine congrArg₂ (· + ·) rfl ?_
  change Finsupp.linearCombination K _ (if x.2 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) =
    Finsupp.linearCombination K _ (if x.2 = a then _ else (0 : I →₀ K))
  split_ifs
  · rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  · rw [map_zero, map_zero]

/-- The multiplication by the letters `x_a₍ₘ₎`. The letters `x_a` transform as the basis vectors of the dual of the
defining representation. -/
theorem lineOp_letterOp_x [Fintype I] (x : I × I) (a : I) (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineOp n τ x (letterOp τ (.inr (.inl a)) m z) =
      Parity.koszulSign K (p x.1 + p x.2) ((vectorRep K p).dual.par a) • letterOp τ (.inr (.inl a)) m (lineOp n τ x z) +
        Finsupp.linearCombination K (fun c => letterOp τ (.inr (.inl c)) m z) ((vectorRep K p).dual.act x a) := by
  have h : (vectorRep K p).dual.act x a =
      if x.1 = a then -Parity.koszulSign K (p x.1 + p x.2) (p a) • Finsupp.single x.2 1 else 0 := by
    ext i
    change -Parity.koszulSign K (p x.1 + p x.2) (p a) * (if x.2 = i then Finsupp.single x.1 (1 : K) else 0) a = _
    by_cases h1 : x.1 = a <;> by_cases h2 : x.2 = i
    · subst h1; subst h2; simp
    · subst h1; simp [h2]
    · subst h2; simp [h1]
    · simp [h1, h2]
  rw [lineOp_letterOp, h]
  refine congrArg₂ (· + ·) rfl ?_
  change Finsupp.linearCombination K _ (if x.1 = a then _ else (0 : (Fin n ⊕ (I ⊕ I)) →₀ K)) = _
  split_ifs
  · rw [map_smul, map_smul, Finsupp.linearCombination_single, Finsupp.linearCombination_single]
  · rw [map_zero, map_zero]

end Letters

/-! ### The operators after the restriction of the index set -/

section Restricted

variable {K : Type*} [Field K] [Algebra ℚ K] {I I₀ : Type*} [DecidableEq I₀] {n : ℕ} {p₀ : I₀ → Parity} {J₀ : Type*}

open Classical in
/-- A family of operators for the index set `I₀`, extended by zero to the index set `I`. -/
private def extendOp {M : Type*} [AddCommGroup M] [Module K M] (e : I₀ → I) (ω : I₀ → ℤ → Module.End K M) (a : I)
    (m : ℤ) : Module.End K M := if h : ∃ b, e b = a then ω h.choose m else 0

omit [Algebra ℚ K] [DecidableEq I₀] in
private theorem extendOp_apply {M : Type*} [AddCommGroup M] [Module K M] {e : I₀ → I} (he : Function.Injective e)
    (ω : I₀ → ℤ → Module.End K M) (b : I₀) : extendOp e ω (e b) = ω b := by
  funext m
  have h : ∃ b', e b' = e b := ⟨b, rfl⟩
  rw [extendOp, dite_eq_left h, he h.choose_spec]

omit [Algebra ℚ K] [DecidableEq I₀] in
private theorem extendOp_of_notMem {M : Type*} [AddCommGroup M] [Module K M] {e : I₀ → I} (ω : I₀ → ℤ → Module.End K M)
    {a : I} (ha : a ∉ Set.range e) (m : ℤ) : extendOp e ω a m = 0 := dite_eq_right ha

variable {p : I → Parity} {τ₀ : GlRep K p₀ J₀} {e : I₀ → I} (he : Function.Injective e) (hp : ∀ a, p (e a) = p₀ a)
include he hp

/-- The derivatives with respect to the letters of one of the families `x`, `y` satisfy the Leibniz rule for the
operators of the same family. -/
private theorem extendOp_leibniz [DecidableEq I] {γ : I₀ → Fin n ⊕ (I₀ ⊕ I₀)} (hγ : Function.Injective γ)
    (hγp : ∀ a, linePar n p₀ (γ a) = p₀ a) (b : I) (hb : b ∈ Set.range e) (k : ℤ) (a : I) (m : ℤ)
    (z : (J₀ →₀ K) ⊗[K] LineFree K n p₀) (hm : m < 0) :
    extendOp e (fun b => letterDeriv τ₀ (γ b)) b k (extendOp e (fun a => letterOp τ₀ (γ a)) a m z) =
      (if a = b ∧ m = k then z else 0) + Parity.koszulSign K (p b) (p a) •
        extendOp e (fun a => letterOp τ₀ (γ a)) a m (extendOp e (fun b => letterDeriv τ₀ (γ b)) b k z) := by
  obtain ⟨b, rfl⟩ := hb
  by_cases ha : a ∈ Set.range e
  · obtain ⟨a, rfl⟩ := ha
    rw [extendOp_apply he, extendOp_apply he, letterDeriv_letterOp τ₀ _ _ _ hm, hγp, hγp, hp, hp]
    refine congrArg₂ (· + ·) (ite_congr (propext ?_) (fun _ => rfl) fun _ => rfl) rfl
    rw [hγ.eq_iff, he.eq_iff]
  · rw [extendOp_of_notMem _ ha, LinearMap.zero_apply, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    exact (ite_eq_right fun h => ha ⟨b, h.1.symm⟩).symm

omit hp in
/-- The derivatives with respect to the letters of one family supercommute with the multiplication by the letters of a
different family. -/
private theorem letterDeriv_extendOp {γ : I₀ → Fin n ⊕ (I₀ ⊕ I₀)} {g : Fin n ⊕ (I₀ ⊕ I₀)} (hg : ∀ a, γ a ≠ g) (k : ℤ)
    (a : I) (m : ℤ) (hm : m < 0) (z : (J₀ →₀ K) ⊗[K] LineFree K n p₀) (hz : letterDeriv τ₀ g k z = 0) :
    letterDeriv τ₀ g k (extendOp e (fun a => letterOp τ₀ (γ a)) a m z) = 0 := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨a, rfl⟩ := ha
    rw [extendOp_apply he, letterDeriv_letterOp τ₀ _ _ _ hm, hz, map_zero, smul_zero, add_zero]
    exact ite_eq_right fun h => hg a h.1
  · rw [extendOp_of_notMem _ ha, LinearMap.zero_apply, map_zero]

variable {J : Type*} [DecidableEq I] {f : J₀ → J} (hf : Function.Injective f) (τ : GlRep K p J)
  (hτ : ∀ j, τ.par (f j) = τ₀.par j)
include hτ

/-- The restriction of the index set commutes with the multiplication by the letters of a family. -/
private theorem lineRestr_extendOp {γ : I₀ → Fin n ⊕ (I₀ ⊕ I₀)} {γ' : I → Fin n ⊕ (I ⊕ I)}
    (h1 : ∀ a, letterIncl n e (γ a) = γ' (e a)) (h2 : ∀ a, a ∉ Set.range e → γ' a ∉ Set.range (letterIncl n e)) (a : I)
    (m : ℤ) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    lineRestr he hf hp (letterOp τ (γ' a) m z) =
      extendOp e (fun a => letterOp τ₀ (γ a)) a m (lineRestr he hf hp z) := by
  by_cases ha : a ∈ Set.range e
  · obtain ⟨a, rfl⟩ := ha
    rw [extendOp_apply he, ← h1, lineRestr_letterOp he hf hp hτ]
  · rw [extendOp_of_notMem _ ha, LinearMap.zero_apply, lineRestr_letterOp_eq_zero he hf hp τ (h2 a ha)]

end Restricted

/-! ### The families -/

section Families

/-- A linear map on a space with a finite basis is given by its values on the basis vectors. -/
private theorem apply_eq_sum {K J M : Type*} [CommRing K] [Fintype J] [AddCommGroup M] [Module K M]
    (F : (J →₀ K) →ₗ[K] M) (u : J →₀ K) : F u = ∑ j, u j • F (Finsupp.single j 1) :=
  (linComb_apply_single F u).symm.trans (linComb_univ _ u)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type u} [Fintype I] [DecidableEq I] {p : I → Parity} {J J' L : Type*}

omit [Fintype I] [Algebra ℚ K] in
/-- **The canonical invariant vector.** Let `B` be a bilinear map on the space of a representation `Y` with a finite
basis, and let `E` be an operator with `E(B(u, v)) = B(E_x u, v) + (-1)^{|x||u|} B(u, E_x v)`, where the matrix unit
`E_x` acts on `v` by the dual representation. Then `E` annihilates the vector `∑_j B(e_j, e_j^*)`. -/
private theorem sum_canonical {M : Type*} [AddCommGroup M] [Module K M] {d : ℕ} (Y : GlRep K p (Fin d)) (x : I × I)
    {B : (Fin d →₀ K) →ₗ[K] (Fin d →₀ K) →ₗ[K] M} {E : Module.End K M}
    (hE : ∀ u v, E (B u v) = B (Y.op x u) v + B (Y.signOp (p x.1 + p x.2) u) (Y.dual.op x v)) :
    E (∑ j, B (Finsupp.single j 1) (Finsupp.single j 1)) = 0 := by
  have h1 : ∀ j, B (Y.op x (Finsupp.single j 1)) (Finsupp.single j 1) =
      ∑ i, Y.act x j i • B (Finsupp.single i 1) (Finsupp.single j 1) := fun j => by
    rw [GlRep.op_single, one_smul]
    exact apply_eq_sum (LinearMap.applyₗ (R := K) (Finsupp.single j 1) ∘ₗ B) _
  have h2 : ∀ j, B (Y.signOp (p x.1 + p x.2) (Finsupp.single j 1)) (Y.dual.op x (Finsupp.single j 1)) =
      -∑ i, Y.act x i j • B (Finsupp.single j 1) (Finsupp.single i 1) := fun j => by
    have e : Y.signOp (p x.1 + p x.2) (Finsupp.single j 1) =
        Parity.koszulSign K (p x.1 + p x.2) (Y.par j) • Finsupp.single j (1 : K) := by
      rw [GlRep.signOp_single, Finsupp.smul_single, smul_eq_mul]
    rw [e, map_smul, LinearMap.smul_apply, apply_eq_sum, ← Finset.sum_neg_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [GlRep.op_single, one_smul, smul_smul, ← neg_smul]
    congr 1
    change _ * (-Parity.koszulSign K (p x.1 + p x.2) (Y.par j) * Y.act x i j) = _
    linear_combination -(Y.act x i j) * Parity.koszulSign_mul_self K (p x.1 + p x.2) (Y.par j)
  rw [map_sum, Finset.sum_congr rfl fun j _ => (hE _ _).trans (congrArg₂ (· + ·) (h1 j) (h2 j)), Finset.sum_add_distrib,
    Finset.sum_neg_distrib, Finset.sum_comm, add_neg_cancel]

omit [Algebra ℚ K] [Fintype I] [DecidableEq I] in
/-- The letters `x_a` and `y_a` for `a ∉ e(I₀)` do not belong to the letters for the index set `I₀`. -/
private theorem notMem_range_letterIncl {n : ℕ} {I₀ : Type*} {e : I₀ → I} {a : I} (ha : a ∉ Set.range e) :
    (.inr (.inr a) : Fin n ⊕ (I ⊕ I)) ∉ Set.range (letterIncl n e) ∧
      (.inr (.inl a) : Fin n ⊕ (I ⊕ I)) ∉ Set.range (letterIncl n e) := by
  constructor
  · rintro ⟨c | c | c, hc⟩
    · exact absurd hc Sum.inl_ne_inr
    · exact absurd (Sum.inr_injective hc) Sum.inl_ne_inr
    · exact ha ⟨c, Sum.inr_injective (Sum.inr_injective hc)⟩
  · rintro ⟨c | c | c, hc⟩
    · exact absurd hc Sum.inl_ne_inr
    · exact ha ⟨c, Sum.inl_injective (Sum.inr_injective hc)⟩
    · exact absurd (Sum.inr_injective hc) Sum.inr_ne_inl

/-- **An invariant vector with a nonzero restriction.** Let `ρ₀` be a representation of contravariant type `l` in `τ`,
where the diagram `l` belongs to the hook for the index set `I₀`. Let `Y` be a representation of covariant type `l` in
the tensor power of the defining representation, with the basis `e_j`. Then `ρ₀` is isomorphic to the dual of `Y`, up
to a change of the parities. The vector `C = ∑_j y(e_j) (e_j^* ⊗ 1)` is invariant, where the operator `y(e_j)` is a
polynomial in the letters `y_a`. The restriction of `C` is not zero, and it does not contain the letters `x_a`. -/
private theorem exists_invariant_vector {I₀ : Type u} [Fintype I₀] [DecidableEq I₀] {J₀ : Type*} {e : I₀ → I}
    {f : J₀ → J} (he : Function.Injective e) (hf : Function.Injective f) (hp : ∀ a, p (e a) = (p ∘ e) a)
    {τ : GlRep K p J} (hfr : ∀ j, j ∈ Set.range f ↔ ∀ a, a ∉ Set.range e → τ.wt j a = 0) {ρ₀ : GlRep K p L}
    {l : YoungDiagram} (hρ₀ : ρ₀.IsContravariant l) {ι : (L →₀ K) →ₗ[K] (J →₀ K)}
    (hι : ∀ x v, ι (ρ₀.op x v) = τ.op x (ι v)) (hιi : Function.Injective ι) (hl : InHook (p ∘ e) l) (n : ℕ) :
    ∃ C : (J →₀ K) ⊗[K] LineFree K n p, (∀ x, lineOp n τ x C = 0) ∧ lineRestr he hf hp C ≠ 0 ∧
      ∀ b k, letterDeriv (zeroAction K (p ∘ e) fun j => τ.par (f j)) (.inr (.inl b)) k (lineRestr he hf hp C) = 0 := by
  classical
  have : CharZero K := algebraRat.charZero K
  -- a representation `Y` of covariant type `l` in the tensor power of `V`; its dual is isomorphic to `ρ₀`, up to a
  -- change of the parities, and the matrix units do not depend on the parities
  obtain ⟨d, Y, fY, hY, hfY, hfYi⟩ := GlRep.exists_isCovariant_tensorPower K hρ₀.inHook
  obtain ⟨q, g, hg⟩ := hY.dual.exists_equivalent hρ₀
  let ι' : (Fin d →₀ K) →ₗ[K] (J →₀ K) := ι ∘ₗ g.toLinearMap
  have hι' : ∀ x v, ι' (Y.dual.op x v) = τ.op x (ι' v) := fun x v =>
    (congrArg ι (hg.map_op x v)).trans (hι x (g v))
  have hι'i : Function.Injective ι' := hιi.comp g.injective
  let w : (Fin d →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p := (TensorProduct.mk K _ _).flip (Voa.vac _) ∘ₗ ι'
  have hw : ∀ v, w v = ι' v ⊗ₜ Voa.vac _ := fun _ => rfl
  have hwx : ∀ x v, lineOp n τ x (w v) = w (Y.dual.op x v) := fun x v => by
    rw [hw, hw, lineOp_tmul, lineDer_vac, TensorProduct.tmul_zero, add_zero, hι']
  -- the invariant vector
  let ωy : I → ℤ → Module.End K ((J →₀ K) ⊗[K] LineFree K n p) := fun a => letterOp τ (.inr (.inr a))
  let B : (Fin d →₀ K) →ₗ[K] (Fin d →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p :=
    LinearMap.mk₂ K (fun u v => powOp ωy l.card (fY u) (w v)) (fun _ _ _ => by simp only [map_add, LinearMap.add_apply])
      (fun _ _ _ => by simp only [map_smul, LinearMap.smul_apply]) (fun _ _ _ => by simp only [map_add])
      fun _ _ _ => by simp only [map_smul]
  have hB : ∀ u v, B u v = powOp ωy l.card (fY u) (w v) := fun _ _ => rfl
  have hC : ∀ x, lineOp n τ x (∑ j, B (Finsupp.single j 1) (Finsupp.single j 1)) = 0 := fun x => by
    refine sum_canonical (M := (J →₀ K) ⊗[K] LineFree K n p) (B := B) (E := lineOp n τ x) Y x fun u v => ?_
    rw [hB, hB, hB, powOp_equivariant (V := vectorRep K p) (fun a m z _ => lineOp_letterOp_y τ x a m z), hfY.map_op,
      hfY.map_signOp, hwx]
  refine ⟨∑ j, B (Finsupp.single j 1) (Finsupp.single j 1), hC, ?_⟩
  clear hC
  -- the restriction of the index set
  let κ : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e) := lineRestr he hf hp
  let τ₀ : GlRep K (p ∘ e) J₀ := zeroAction K (p ∘ e) fun j => τ.par (f j)
  let γy : I₀ → Fin n ⊕ (I₀ ⊕ I₀) := fun a => .inr (.inr a)
  have hγy : Function.Injective γy := Sum.inr_injective.comp Sum.inr_injective
  let ωy₀ : I → ℤ → Module.End K ((J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) :=
    extendOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) e fun a => letterOp τ₀ (γy a)
  have hκy : ∀ a m z, m < 0 → κ (ωy a m z) = ωy₀ a m (κ z) := fun a m z _ =>
    lineRestr_extendOp he hp hf τ (fun _ => rfl) (γ := γy) (γ' := fun a => .inr (.inr a)) (fun _ => rfl)
      (fun a ha => (notMem_range_letterIncl ha).1) a m z
  -- the restrictions of the vectors `e_j^* ⊗ 1`
  have hκw : ∀ v, κ (w v) = basisRestr hf (ι' v) ⊗ₜ Voa.vac _ := fun v => lineRestr_tmul_vac he hf hp (ι' v)
  have hwt : ∀ j i, ι' (Finsupp.single j 1) i ≠ 0 → ∀ a, τ.wt i a = -Y.wt j a := fun j i h a =>
    congrFun (hasWeight_iff.mp ((hasWeight_single j 1).map hι') i h) a
  let S : Finset (Fin d) := Finset.univ.filter fun j => ∀ a, a ∉ Set.range e → Y.wt j a = 0
  have hS : ∀ j, j ∈ S ↔ ∀ a, a ∉ Set.range e → Y.wt j a = 0 := fun j => by simp [S]
  have hκC : κ (∑ j, B (Finsupp.single j 1) (Finsupp.single j 1)) =
      ∑ j ∈ S, powOp ωy₀ l.card (fY (Finsupp.single j 1)) (κ (w (Finsupp.single j 1))) := by
    have h1 : κ (∑ j, B (Finsupp.single j 1) (Finsupp.single j 1)) =
        ∑ j, powOp ωy₀ l.card (fY (Finsupp.single j 1)) (κ (w (Finsupp.single j 1))) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ => map_powOp (M := (J →₀ K) ⊗[K] LineFree K n p)
        (M' := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) (κ := κ) hκy l.card (fY (Finsupp.single j 1))
          (w (Finsupp.single j 1))
    refine h1.trans (Finset.sum_subset (Finset.subset_univ S) fun j _ hj => ?_).symm
    -- the other vectors are mapped to zero
    have h2 : basisRestr hf (ι' (Finsupp.single j 1)) = 0 := Finsupp.ext fun i => by
      by_contra hi
      refine hj ((hS j).mpr fun a ha => ?_)
      have h3 := (hfr (f i)).mp ⟨i, rfl⟩ a ha
      rw [hwt j (f i) hi a] at h3
      exact neg_eq_zero.mp h3
    rw [hκw, h2, TensorProduct.zero_tmul, map_zero]
  have hD0 : ∀ (γ : I₀ → Fin n ⊕ (I₀ ⊕ I₀)) (b : I₀) (k : ℤ) (v : Fin d →₀ K),
      letterDeriv τ₀ (γ b) k (κ (w v)) = 0 := fun γ b k v => by rw [hκw, letterDeriv_tmul_vac]
  refine ⟨fun h => ?_, fun b k => ?_⟩
  · -- the restrictions of the vectors `e_j^* ⊗ 1`, `j ∈ S`, are linearly independent
    have hlin : ∀ c : Fin d → K, ∑ j ∈ S, c j • κ (w (Finsupp.single j 1)) = 0 → ∀ j ∈ S, c j = 0 := by
      intro c hc
      let v : Fin d →₀ K := ∑ j ∈ S, c j • Finsupp.single j 1
      have h1 : κ (w v) = 0 := by
        rw [← hc]
        simp only [v, map_sum, map_smul]
      have h2 : basisRestr hf (ι' v) = 0 := Finsupp.ext fun i => by
        rw [hκw] at h1
        have h3 := congrArg (tensorCoord i) h1
        rw [tensorCoord_tmul, map_zero] at h3
        exact (smul_eq_zero.mp h3).resolve_right (commOPE_isLie _).vac_ne_zero
      have h3 : ι' v = 0 := Finsupp.ext fun i => by
        by_cases hi : i ∈ Set.range f
        · obtain ⟨i, rfl⟩ := hi
          exact DFunLike.congr_fun h2 i
        · rw [show ι' v = ∑ j ∈ S, c j • ι' (Finsupp.single j 1) by simp only [v, map_sum, map_smul],
            Finsupp.finsetSum_apply]
          refine Finset.sum_eq_zero fun j hj => ?_
          by_contra h4
          refine hi ((hfr i).mpr fun a ha => ?_)
          rw [hwt j i (right_ne_zero_of_mul h4) a, (hS j).mp hj a ha, neg_zero]
      have h4 : v = 0 := hι'i (h3.trans (map_zero _).symm)
      intro j hj
      have h5 := DFunLike.congr_fun h4 j
      rw [Finsupp.finsetSum_apply, Finset.sum_eq_single j (fun i _ hi => by
        rw [Finsupp.smul_apply, Finsupp.single_eq_of_ne (Ne.symm hi), smul_zero]) (fun h => absurd hj h),
        Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one] at h5
      exact h5
    -- so the tensors `fY(e_j)`, `j ∈ S`, would be zero
    have h1 := eq_zero_of_sum_powOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) (P := (· ∈ Set.range e)) (ω := ωy₀)
      (D := extendOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) e fun b => letterDeriv τ₀ (γy b))
      (s := fun b a => Parity.koszulSign K (p b) (p a))
      (fun b hb k a m z hm => extendOp_leibniz he hp hγy (fun _ => rfl) b hb k a m z hm)
      (S := S) (w := fun j => κ (w (Finsupp.single j 1))) hlin (fun j _ b hb k => by
        obtain ⟨b, rfl⟩ := hb
        rw [extendOp_apply he]
        exact hD0 γy b k _) l.card (fun j => fY (Finsupp.single j 1)) (hκC.symm.trans h)
    obtain ⟨j₀, hj₀⟩ := hY.dual.exists_wt_eq_zero he hl
    have hj₀S : ∀ a, a ∉ Set.range e → Y.wt j₀ a = 0 := fun a ha => neg_eq_zero.mp (hj₀ a ha)
    have h2 : fY (Finsupp.single j₀ 1) = 0 := Finsupp.ext fun i => by
      by_contra hi
      refine hi (h1 j₀ ((hS j₀).mpr hj₀S) i ((all_of_wt_eq_zero (V := vectorRep K p) (ε := 1)
        (fun a b => one_mul _) l.card i).2 fun b hb => ?_))
      rw [hasWeight_iff.mp ((hasWeight_single j₀ 1).map hfY.map_op) i hi]
      exact hj₀S b hb
    exact one_ne_zero (Finsupp.single_eq_zero.mp (hfYi (h2.trans (map_zero fY).symm)))
  · -- the vector contains no letters `x`
    change letterDeriv τ₀ _ k (κ _) = 0
    rw [hκC, map_sum]
    refine Finset.sum_eq_zero fun j _ => LinearMap.mem_ker.mp ?_
    exact powOp_mem (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) (fun a m hm z hz => LinearMap.mem_ker.mpr
      (letterDeriv_extendOp he (fun a h => absurd (Sum.inr_injective h) Sum.inr_ne_inl) k a m hm z
        (LinearMap.mem_ker.mp hz))) _ _ (LinearMap.mem_ker.mpr (hD0 (fun b => .inr (.inl b)) b k _))

/-- **Equivariant maps with a nonzero restriction.** Let `e : I₀ → I` be an injective map of the index sets, let `τ`
be a representation of `𝔤𝔩(I)` with the basis `J`, and let the image of the injective map `f : J₀ → J` consist of the
basis vectors whose weights vanish for all indices outside of `e(I₀)`. Suppose that `τ` contains a representation `ρ₀`
of contravariant type `l`, and let `σ` be a representation of contravariant type `m`, where the diagrams `l` and `m`
belong to the hook for the index set `I₀`. Then there is an equivariant map `Φ` from `σ` to `τ ⊗ F`, where `F` is the
algebra of the letters, with the following property. **For every basis vector `j` of `σ` whose weights vanish for all
indices outside of `e(I₀)` the restriction of the vector `Φ_j` to the index sets `I₀`, `J₀` is not zero**, and there
are such basis vectors. -/
theorem exists_equivariant_family {I₀ : Type u} [Fintype I₀] {p₀ : I₀ → Parity} {J₀ : Type*} {e : I₀ → I} {f : J₀ → J}
    (he : Function.Injective e) (hf : Function.Injective f) (hp : ∀ a, p (e a) = p₀ a) {τ : GlRep K p J}
    (hfr : ∀ j, j ∈ Set.range f ↔ ∀ a, a ∉ Set.range e → τ.wt j a = 0) {ρ₀ : GlRep K p L} {l m : YoungDiagram}
    (hρ₀ : ρ₀.IsContravariant l) {ι : (L →₀ K) →ₗ[K] (J →₀ K)} (hι : ∀ x v, ι (ρ₀.op x v) = τ.op x (ι v))
    (hιi : Function.Injective ι) {σ : GlRep K p J'} (hσ : σ.IsContravariant m) (hl : InHook p₀ l) (hm : InHook p₀ m)
    (n : ℕ) : ∃ Φ : J' → (J →₀ K) ⊗[K] LineFree K n p,
      (∀ x j, lineOp n τ x (Φ j) = Finsupp.linearCombination K Φ (σ.act x j)) ∧
        (∃ j, ∀ a, a ∉ Set.range e → σ.wt j a = 0) ∧
          ∀ j, (∀ a, a ∉ Set.range e → σ.wt j a = 0) → lineRestr he hf hp (Φ j) ≠ 0 := by
  classical
  have : CharZero K := algebraRat.charZero K
  obtain rfl : p ∘ e = p₀ := funext hp
  obtain ⟨C, hC, hC0, hC1⟩ := exists_invariant_vector he hf hp hfr hρ₀ hι hιi hl n
  -- `σ` is a subrepresentation of a tensor power of the dual of the defining representation
  obtain ⟨q, φ, hφ, hφi⟩ := hσ.exists_hom_tensorPower
  let ωx : I → ℤ → Module.End K ((J →₀ K) ⊗[K] LineFree K n p) := fun a => letterOp τ (.inr (.inl a))
  let F : (J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p :=
    LinearMap.applyₗ (R := K) C ∘ₗ powOp (M := (J →₀ K) ⊗[K] LineFree K n p) ωx m.card ∘ₗ φ
  have hF : ∀ x v, lineOp n τ x (F v) = F (σ.op x v) := fun x v => by
    change lineOp n τ x (powOp ωx _ (φ v) C) = powOp ωx _ (φ (σ.op x v)) C
    rw [powOp_equivariant (V := (vectorRep K p).dual) (fun a m z _ => lineOp_letterOp_x τ x a m z), hC, map_zero,
      add_zero, hφ.map_op, GlRep.shift_op]
  refine ⟨fun j => F (Finsupp.single j 1), fun x j => ?_, hσ.exists_wt_eq_zero he hm, fun j hj h0 => ?_⟩
  · rw [hF, GlRep.op_single, one_smul]
    exact (linComb_apply_single (M := (J →₀ K) ⊗[K] LineFree K n p) F _).symm
  -- the restriction of the index set
  let κ : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e) := lineRestr he hf hp
  let τ₀ : GlRep K (p ∘ e) J₀ := zeroAction K (p ∘ e) fun j => τ.par (f j)
  let γx : I₀ → Fin n ⊕ (I₀ ⊕ I₀) := fun a => .inr (.inl a)
  have hγx : Function.Injective γx := Sum.inr_injective.comp Sum.inl_injective
  let ωx₀ : I → ℤ → Module.End K ((J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) :=
    extendOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) e fun a => letterOp τ₀ (γx a)
  have hκx : ∀ a m z, m < 0 → κ (ωx a m z) = ωx₀ a m (κ z) := fun a m z _ =>
    lineRestr_extendOp he hp hf τ (fun _ => rfl) (γ := γx) (γ' := fun a => .inr (.inl a)) (fun _ => rfl)
      (fun a ha => (notMem_range_letterIncl ha).2) a m z
  have h1 : κ (F (Finsupp.single j 1)) = powOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) ωx₀ m.card
      (φ (Finsupp.single j 1)) (κ C) := map_powOp (M := (J →₀ K) ⊗[K] LineFree K n p)
        (M' := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) (κ := κ) hκx m.card (φ (Finsupp.single j 1)) C
  -- the tensor `φ(e_j)` would be zero
  have h2 := eq_zero_of_sum_powOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) (P := (· ∈ Set.range e)) (ω := ωx₀)
    (D := extendOp (M := (J₀ →₀ K) ⊗[K] LineFree K n (p ∘ e)) e fun b => letterDeriv τ₀ (γx b))
    (s := fun b a => Parity.koszulSign K (p b) (p a))
    (fun b hb k a m z hm => extendOp_leibniz he hp hγx (fun _ => rfl) b hb k a m z hm)
    (S := {()}) (w := fun _ : Unit => κ C)
    (fun c hc _ _ => (smul_eq_zero.mp (by simpa using hc)).resolve_right hC0) (fun _ _ b hb k => by
      obtain ⟨b, rfl⟩ := hb
      rw [extendOp_apply he]
      exact hC1 b k) m.card (fun _ => φ (Finsupp.single j 1)) (by
        rw [Finset.sum_singleton]; exact h1.symm.trans h0)
  have h3 : φ (Finsupp.single j 1) = 0 := Finsupp.ext fun i => by
    by_contra hi
    refine hi (h2 () (Finset.mem_singleton_self _) i ((all_of_wt_eq_zero (V := (vectorRep K p).dual) (ε := -1)
      (fun a b => (neg_mul_neg _ _).trans (one_mul _)) m.card i).2 fun b hb => ?_))
    exact (congrFun (hasWeight_iff.mp ((hasWeight_single j 1).map hφ.map_op) i hi) b).trans (hj b hb)
  exact one_ne_zero (Finsupp.single_eq_zero.mp (hφi (h3.trans (map_zero φ).symm)))

end Families

end W1Infinity.BRST

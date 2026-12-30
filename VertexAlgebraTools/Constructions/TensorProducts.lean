module

public import VertexAlgebraTools.Constructions.SuperTensorProducts
public import VertexAlgebraTools.Basic.Words
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Tensor products of vertex algebras

The tensor product `V ⊗ W` of two vertex algebras has the products
`(a ⊗ b)₍ₙ₎(c ⊗ d) = ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d` (`prod_tmul`). The tensor product of the underlying
vertex superalgebras is even since the two factors are even. This file provides

* the modes of `a ⊗ 1` and `1 ⊗ b` (`prod_tmul_vac_left`, `prod_vac_tmul_right`);
* the inclusions of the factors and the tensor product of two homomorphisms, also when they are
  semilinear over a change of base ring (`IsVertexHom.tensor`);
* a criterion for a linear map out of `V ⊗ W` to be a homomorphism (`isVertexHom_of_tensor`), and
  the associativity and symmetry isomorphisms.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexAlgebra R V] [AddCommGroup W] [Module R W] [VertexAlgebra R W]

/-- The tensor product of two vertex algebras. -/
instance instTensor : VertexAlgebra R (V ⊗[R] W) where
  odd_eq_zero x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change tensorProj Parity.odd (a ⊗ₜ[R] b) = 0
      rw [tensorProj_odd_tmul, VertexAlgebra.odd_eq_zero, VertexAlgebra.odd_eq_zero,
        TensorProduct.tmul_zero, TensorProduct.zero_tmul, add_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]

theorem vac_tensor : vac (𝕜 := R) (V := V ⊗[R] W) = vac (𝕜 := R) ⊗ₜ vac (𝕜 := R) := rfl

theorem T_tmul (a : V) (b : W) : T (𝕜 := R) (a ⊗ₜ[R] b) =
    T (𝕜 := R) a ⊗ₜ b + a ⊗ₜ T (𝕜 := R) b := rfl

/-- The product of two pure tensors, as a sum over any interval that contains the support. -/
theorem prod_tmul (n : ℤ) (a c : V) (b d : W) {A B : ℤ}
    (hA : ∀ r : ℤ, r < A → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0)
    (hB : ∀ r : ℤ, B < r → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) :
    prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      ∑ r ∈ Finset.Icc A B, prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := by
  have e : ∀ r : ℤ, tensorProdTerm (𝕜 := R) n r a b c d =
      prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := by
    intro r
    rw [tensorProdTerm_homog n r (VertexAlgebra.proj_even_eq b) (VertexAlgebra.proj_even_eq c),
      Parity.koszulSign_even_left, one_smul]
  change tensorProd (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = _
  rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc n a b c d (A := A) (B := B)
    (fun r hr => (e r).trans (hA r hr)) (fun r hr => (e r).trans (hB r hr))]
  exact Finset.sum_congr rfl fun r _ => e r

/-- The support of the sum in `prod_tmul` is bounded. -/
theorem exists_prod_tmul_bounds (n : ℤ) (a c : V) (b d : W) : ∃ A B : ℤ,
    (∀ r : ℤ, r < A → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) ∧
    (∀ r : ℤ, B < r → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) := by
  obtain ⟨M, hM⟩ := truncation (𝕜 := R) a c
  obtain ⟨M', hM'⟩ := truncation (𝕜 := R) b d
  refine ⟨n - 1 - M', M, fun r hr => ?_, fun r hr => ?_⟩
  · rw [hM' _ (by omega), TensorProduct.tmul_zero]
  · rw [hM _ (by omega), TensorProduct.zero_tmul]

/-- The modes of `a ⊗ 1`. -/
theorem prod_tmul_vac_left (n : ℤ) (a c : V) (d : W) :
    prod (𝕜 := R) n (a ⊗ₜ[R] vac (𝕜 := R)) (c ⊗ₜ[R] d) = prod (𝕜 := R) n a c ⊗ₜ d := by
  rw [prod_tmul (A := n) (B := n)]
  · rw [Finset.Icc_self, Finset.sum_singleton]
    have e : n - 1 - n = -1 := by omega
    rw [e, vac_neg_one]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.tmul_zero]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.tmul_zero]

/-- The modes of `1 ⊗ b`. -/
theorem prod_vac_tmul_right (n : ℤ) (c : V) (b d : W) :
    prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ prod (𝕜 := R) n b d := by
  rw [prod_tmul (A := -1) (B := -1)]
  · rw [Finset.Icc_self, Finset.sum_singleton]
    have e : n - 1 - -1 = n := by omega
    rw [e, vac_neg_one]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.zero_tmul]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.zero_tmul]

/-- `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`. -/
theorem tmul_eq_prod (a : V) (b : W) : a ⊗ₜ[R] b =
    prod (𝕜 := R) (-1) (a ⊗ₜ[R] vac (𝕜 := R)) (vac (𝕜 := R) ⊗ₜ[R] b) := by
  rw [prod_tmul_vac_left, prod_neg_one_vac]

theorem iter_T_left (r : ℕ) (a : V) :
    ((T (𝕜 := R))^[r]) (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) =
      ((T (𝕜 := R))^[r]) a ⊗ₜ vac (𝕜 := R) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_tmul, T_vac,
      TensorProduct.tmul_zero, add_zero]

theorem iter_T_right (r : ℕ) (b : W) :
    ((T (𝕜 := R))^[r]) (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) =
      vac (𝕜 := R) ⊗ₜ ((T (𝕜 := R))^[r]) b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_tmul, T_vac,
      TensorProduct.zero_tmul, zero_add]

variable (R V W) in
/-- The inclusion `a ↦ a ⊗ 1`. -/
def tensorInl : VertexAlgHom R V (V ⊗[R] W) :=
  IsVertexHom.toHom (φ := (TensorProduct.mk R V W).flip (vac (𝕜 := R)))
    ⟨rfl, fun n a b => (prod_tmul_vac_left n a b (vac (𝕜 := R))).symm⟩

variable (R V W) in
/-- The inclusion `b ↦ 1 ⊗ b`. -/
def tensorInr : VertexAlgHom R W (V ⊗[R] W) :=
  IsVertexHom.toHom (φ := TensorProduct.mk R V W (vac (𝕜 := R)))
    ⟨rfl, fun n a b => (prod_vac_tmul_right n (vac (𝕜 := R)) a b).symm⟩

@[simp] theorem tensorInl_apply (a : V) : tensorInl R V W a = a ⊗ₜ vac (𝕜 := R) := rfl

@[simp] theorem tensorInr_apply (b : W) : tensorInr R V W b = vac (𝕜 := R) ⊗ₜ b := rfl

/-! ### Homomorphisms out of a tensor product -/

/-- The vectors `a ⊗ 1` and `1 ⊗ b` generate `V ⊗ W`. -/
theorem allWords_tensor : allWords R (Sum.elim (fun a : V => a ⊗ₜ[R] vac (𝕜 := R) (V := W))
    fun b : W => vac (𝕜 := R) ⊗ₜ b) = ⊤ := by
  refine top_unique fun x _ => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have h1 := creation_mem_allWords (R := R) (Sum.inr b) 0 (vac_mem_allWords
      (Sum.elim (fun a : V => a ⊗ₜ[R] vac (𝕜 := R) (V := W)) fun b : W => vac (𝕜 := R) ⊗ₜ b))
    have h2 := creation_mem_allWords (R := R) (Sum.inl a) 0 h1
    have e : (-1 : ℤ) - ((0 : ℕ) : ℤ) = -1 := by norm_num
    rw [e, prod_neg_one_vac, Sum.elim_inl, Sum.elim_inr, ← tmul_eq_prod] at h2
    exact h2
  | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)

section Hom

variable {S U : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup U] [Module S U]
  [VertexAlgebra S U]

/-- A linear map out of `V ⊗ W` is a homomorphism if it preserves the vacuum and intertwines the
modes of `a ⊗ 1` and of `1 ⊗ b`. -/
theorem isVertexHom_of_tensor {φ : V ⊗[R] W →ₛₗ[σ] U}
    (hvac : φ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := S))
    (hl : ∀ (n : ℤ) (a c : V) (d : W), φ (prod (𝕜 := R) n a c ⊗ₜ d) =
      prod (𝕜 := S) n (φ (a ⊗ₜ vac (𝕜 := R))) (φ (c ⊗ₜ d)))
    (hr : ∀ (n : ℤ) (b d : W) (c : V), φ (c ⊗ₜ prod (𝕜 := R) n b d) =
      prod (𝕜 := S) n (φ (vac (𝕜 := R) ⊗ₜ b)) (φ (c ⊗ₜ d))) : IsVertexHom φ := by
  refine isVertexHom_of_modes (g' := fun i => φ (Sum.elim
    (fun a : V => a ⊗ₜ[R] vac (𝕜 := R) (V := W)) (fun b : W => vac (𝕜 := R) ⊗ₜ b) i))
    allWords_tensor hvac fun i n v => ?_
  induction v using TensorProduct.inductionOn with
  | tmul c d =>
    cases i with
    | inl a => rw [Sum.elim_inl, prod_tmul_vac_left, hl]
    | inr b => rw [Sum.elim_inr, prod_vac_tmul_right, hr]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

variable {V' W' : Type*} [AddCommGroup V'] [Module S V'] [VertexAlgebra S V'] [AddCommGroup W']
  [Module S W'] [VertexAlgebra S W']

/-- The tensor product of two homomorphisms that are semilinear over the same ring map. -/
theorem IsVertexHom.tensor {f : V →ₛₗ[σ] V'} {g : W →ₛₗ[σ] W'} (hf : IsVertexHom f)
    (hg : IsVertexHom g) : IsVertexHom (TensorProduct.map f g) := by
  refine isVertexHom_of_tensor ?_ (fun n a c d => ?_) fun n b d c => ?_
  · rw [TensorProduct.map_tmul, hf.map_vac, hg.map_vac]; rfl
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hf.map_prod,
      hg.map_vac, prod_tmul_vac_left]
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hg.map_prod,
      hf.map_vac, prod_vac_tmul_right]

end Hom

section Linear

variable {V' W' U : Type*} [AddCommGroup V'] [Module R V'] [VertexAlgebra R V'] [AddCommGroup W']
  [Module R W'] [VertexAlgebra R W'] [AddCommGroup U] [Module R U] [VertexAlgebra R U]

theorem hom_comp_apply (g : VertexAlgHom R V' W') (f : VertexAlgHom R V V') (a : V) :
    (g.comp f) a = g (f a) := rfl

theorem hom_id_apply (a : V) : VertexAlgHom.id (𝕜 := R) V a = a := rfl

/-- The tensor product of two homomorphisms. -/
def tensorHom (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') :
    VertexAlgHom R (V ⊗[R] W) (V' ⊗[R] W') :=
  ((isVertexHom_of_hom f).tensor (isVertexHom_of_hom g)).toHom

@[simp] theorem tensorHom_tmul (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (a : V) (b : W) :
    tensorHom f g (a ⊗ₜ b) = f a ⊗ₜ g b := rfl

variable (R V W U) in
/-- Associativity of the tensor product. -/
def tensorAssoc : VertexAlgHom R ((V ⊗[R] W) ⊗[R] U) (V ⊗[R] (W ⊗[R] U)) :=
  IsVertexHom.toHom (φ := (TensorProduct.assoc R V W U).toLinearMap) <| by
    refine isVertexHom_of_tensor rfl (fun n x y u => ?_) fun n b d c => ?_
    · induction x using TensorProduct.inductionOn with
      | tmul a b =>
        -- write `a ⊗ b` as a product, so that only the modes of `a ⊗ 1` and `1 ⊗ b` occur
        have key : ∀ (a : V) (n : ℤ) (y : V ⊗[R] W), TensorProduct.assoc R V W U
            (prod (𝕜 := R) n (a ⊗ₜ[R] vac (𝕜 := R)) y ⊗ₜ[R] u) =
            prod (𝕜 := R) n (a ⊗ₜ[R] vac (𝕜 := R)) (TensorProduct.assoc R V W U (y ⊗ₜ u)) := by
          intro a n y
          induction y using TensorProduct.inductionOn with
          | tmul c d =>
            rw [prod_tmul_vac_left, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, prod_tmul_vac_left]
          | add y z hy hz =>
            rw [map_add, TensorProduct.add_tmul, map_add, hy, hz, TensorProduct.add_tmul, map_add,
              map_add]
        have key' : ∀ (b : W) (n : ℤ) (y : V ⊗[R] W), TensorProduct.assoc R V W U
            (prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] b) y ⊗ₜ[R] u) =
            prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] (b ⊗ₜ[R] vac (𝕜 := R)))
              (TensorProduct.assoc R V W U (y ⊗ₜ u)) := by
          intro b n y
          induction y using TensorProduct.inductionOn with
          | tmul c d =>
            rw [prod_vac_tmul_right, TensorProduct.assoc_tmul, TensorProduct.assoc_tmul, prod_vac_tmul_right,
              prod_tmul_vac_left]
          | add y z hy hz =>
            rw [map_add, TensorProduct.add_tmul, map_add, hy, hz, TensorProduct.add_tmul, map_add,
              map_add]
        change TensorProduct.assoc R V W U _ = prod (𝕜 := R) n
          (TensorProduct.assoc R V W U ((a ⊗ₜ[R] b) ⊗ₜ[R] vac (𝕜 := R)))
          (TensorProduct.assoc R V W U (y ⊗ₜ[R] u))
        rw [TensorProduct.assoc_tmul, tmul_eq_prod a b, tmul_eq_prod a (b ⊗ₜ[R] vac (𝕜 := R)),
          iterate_formula, iterate_formula]
        have hev : ∃ M : ℕ, ∀ j : ℕ, M ≤ j →
            ((-1 : R) ^ j * genChoose ((-1 : ℤ) : R) j) •
            (prod (𝕜 := R) (-1 - j) (a ⊗ₜ[R] vac (𝕜 := R)) (prod (𝕜 := R) (n + j)
              (vac (𝕜 := R) ⊗ₜ[R] b) y) - intSign R (-1) • prod (𝕜 := R) (n + -1 - j)
                (vac (𝕜 := R) ⊗ₜ[R] b) (prod (𝕜 := R) j (a ⊗ₜ[R] vac (𝕜 := R)) y)) = 0 := by
          obtain ⟨M, hM⟩ := truncation (𝕜 := R) (vac (𝕜 := R) ⊗ₜ[R] b) y
          obtain ⟨M', hM'⟩ := truncation (𝕜 := R) (a ⊗ₜ[R] vac (𝕜 := R)) y
          refine ⟨max ((M : ℤ) - n).toNat M', fun j hj => ?_⟩
          rw [hM _ (by omega), hM' _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]
        have h1 := map_finiteSum_add ((TensorProduct.assoc R V W U).toLinearMap ∘ₗ
          (TensorProduct.mk R (V ⊗[R] W) U).flip u) hev
        refine h1.trans (finiteSum_congr fun j => ?_)
        rw [map_smul, map_sub, map_smul]
        change _ • (TensorProduct.assoc R V W U (_ ⊗ₜ[R] u) - _ • TensorProduct.assoc R V W U
          (_ ⊗ₜ[R] u)) = _
        rw [key, key', key', key]
      | add x z hx hz =>
        rw [map_add, LinearMap.add_apply, TensorProduct.add_tmul, map_add, hx, hz,
          TensorProduct.add_tmul, map_add, map_add, LinearMap.add_apply]
    · induction c using TensorProduct.inductionOn with
      | tmul a c =>
        change a ⊗ₜ[R] (c ⊗ₜ[R] prod (𝕜 := R) n b d) = prod (𝕜 := R) n
          (vac (𝕜 := R) ⊗ₜ[R] (vac (𝕜 := R) ⊗ₜ[R] b)) (a ⊗ₜ[R] (c ⊗ₜ[R] d))
        rw [prod_vac_tmul_right, prod_vac_tmul_right]
      | add x z hx hz =>
        rw [TensorProduct.add_tmul, map_add, hx, hz, TensorProduct.add_tmul, map_add, map_add]

@[simp] theorem tensorAssoc_tmul (a : V) (b : W) (c : U) :
    tensorAssoc R V W U ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := rfl

variable (R V W) in
/-- Symmetry of the tensor product. -/
def tensorComm : VertexAlgHom R (V ⊗[R] W) (W ⊗[R] V) :=
  IsVertexHom.toHom (φ := (TensorProduct.comm R V W).toLinearMap) <| by
    refine isVertexHom_of_tensor rfl (fun n a c d => ?_) fun n b d c => ?_
    · change d ⊗ₜ[R] prod (𝕜 := R) n a c = prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] a) (d ⊗ₜ[R] c)
      rw [prod_vac_tmul_right]
    · change prod (𝕜 := R) n b d ⊗ₜ[R] c = prod (𝕜 := R) n (b ⊗ₜ[R] vac (𝕜 := R)) (d ⊗ₜ[R] c)
      rw [prod_tmul_vac_left]

@[simp] theorem tensorComm_tmul (a : V) (b : W) : tensorComm R V W (a ⊗ₜ b) = b ⊗ₜ a := rfl

end Linear

end VertexAlgebraTools

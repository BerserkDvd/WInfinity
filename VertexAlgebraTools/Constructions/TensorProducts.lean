module

public import VertexAlgebraTools.Constructions.SuperTensorProducts
public import VertexAlgebraTools.Basic.ParityOperators
public import VertexAlgebraTools.Basic.Words
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tensor products of vertex algebras

Let `V` and `W` be vertex superalgebras. If the vectors `b ∈ W` and `c ∈ V` are even or odd, with the parities `|b|` and
`|c|`, then the products in the tensor product `V ⊗ W` are

`(a ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d`   (`prod_tmul_of_homogeneous`).

The sign is one, if `W` has no odd vectors (`prod_tmul`). If neither `V` nor `W` has odd vectors, then `V ⊗ W` has none
(`instTensor`). This file provides

* the modes of `a ⊗ 1` and `1 ⊗ b`: `(a ⊗ 1)₍ₙ₎(c ⊗ d) = a₍ₙ₎c ⊗ d` (`prod_tmul_vac_left`) and
  `(1 ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} c ⊗ b₍ₙ₎d` (`prod_right_of_homogeneous`, `prod_vac_tmul_right`). In terms of the
  operator `signTwist q`, which is `v ↦ (-1)^{q|v|} v`, the second formula holds for all `c` (`prod_right_signTwist`);
* the inclusions of the factors (`tensorInl`, `tensorInr`). If the words in the vectors `gᵢ` span `V` and the words in
  the vectors `hⱼ` span `W`, then the words in the `gᵢ ⊗ 1` and `1 ⊗ hⱼ` span `V ⊗ W` (`allWords_tensor_of`);
* a criterion for a linear map out of `V ⊗ W` to be a homomorphism (`isVertexHom_of_tensor_of_homogeneous`,
  `isVertexHom_of_tensor`);
* the tensor product of two homomorphisms (`tensorHom`), also when they are semilinear over a change of base ring
  (`IsVertexHom.superTensor`, `IsVertexHom.tensor`);
* the associativity isomorphism (`tensorAssoc`), and the exchange of the factors, which is `a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a`
  (`superTensorComm`, `tensorComm`).
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-! ### The parity, the vacuum and the translation operator -/

/-- If two vertex superalgebras have no odd vectors, then their tensor product has none. -/
instance [AllEven R V] [AllEven R W] : AllEven R (V ⊗[R] W) where
  odd_eq_zero x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b =>
      change tensorProj Parity.odd (a ⊗ₜ[R] b) = 0
      rw [tensorProj_odd_tmul, AllEven.odd_eq_zero, AllEven.odd_eq_zero, TensorProduct.tmul_zero,
        TensorProduct.zero_tmul, add_zero]
    | add x y hx hy => rw [map_add, hx, hy, add_zero]

/-- The tensor product of two vertex algebras. -/
instance instTensor {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
    [AddCommGroup W] [Module R W] [VertexAlgebra R W] : VertexAlgebra R (V ⊗[R] W) where
  odd_eq_zero := AllEven.odd_eq_zero (R := R) (V := V ⊗[R] W)

/-- The vacuum of the tensor product. -/
theorem vac_tensor : vac (𝕜 := R) (V := V ⊗[R] W) = vac (𝕜 := R) ⊗ₜ vac (𝕜 := R) := rfl

/-- The translation operator of the tensor product: `∂(a ⊗ b) = ∂a ⊗ b + a ⊗ ∂b`. -/
theorem T_tmul (a : V) (b : W) : T (𝕜 := R) (a ⊗ₜ[R] b) = T (𝕜 := R) a ⊗ₜ b + a ⊗ₜ T (𝕜 := R) b := rfl

/-- The tensor product of two vectors of the parities `p` and `q` has the parity `p + q`. -/
theorem proj_tmul {p q : Parity} {a : V} {b : W} (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) :
    proj (𝕜 := R) (p + q) (a ⊗ₜ[R] b) = a ⊗ₜ b := tensorProj_tmul_homog ha hb

/-- The even and the odd part of `a ⊗ 1`. -/
theorem proj_tmul_vac (q : Parity) (a : V) :
    proj (𝕜 := R) q (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) = proj (𝕜 := R) q a ⊗ₜ vac (𝕜 := R) := by
  change tensorProj q _ = _
  cases q <;> simp [proj_vac, proj_odd_vac]

/-- The even and the odd part of `1 ⊗ b`. -/
theorem proj_vac_tmul (q : Parity) (b : W) :
    proj (𝕜 := R) q (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) = vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) q b := by
  change tensorProj q _ = _
  cases q <;> simp [proj_vac, proj_odd_vac]

/-- The vector `a ⊗ 1` has the parity of `a`, for the even or odd part `a` of any vector. -/
private theorem proj_proj_tmul_vac (q : Parity) (a : V) : proj (𝕜 := R) q (proj (𝕜 := R) q a ⊗ₜ[R]
    vac (𝕜 := R) (V := W)) = proj (𝕜 := R) q a ⊗ₜ vac (𝕜 := R) := by rw [proj_tmul_vac, proj_self]

/-- The vector `1 ⊗ b` has the parity of `b`, for the even or odd part `b` of any vector. -/
private theorem proj_vac_tmul_proj (q : Parity) (b : W) : proj (𝕜 := R) q (vac (𝕜 := R) (V := V) ⊗ₜ[R]
    proj (𝕜 := R) q b) = vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) q b := by rw [proj_vac_tmul, proj_self]

/-- The operator `v ↦ (-1)^{q|v|} v` on a tensor product. -/
theorem signTwist_tmul (q : Parity) (a : V) (b : W) :
    signTwist (𝕜 := R) q (a ⊗ₜ[R] b) = signTwist (𝕜 := R) q a ⊗ₜ signTwist (𝕜 := R) q b := by
  have key : ∀ r s, signTwist (𝕜 := R) q (proj (𝕜 := R) r a ⊗ₜ[R] proj (𝕜 := R) s b) =
      signTwist (𝕜 := R) q (proj (𝕜 := R) r a) ⊗ₜ signTwist (𝕜 := R) q (proj (𝕜 := R) s b) := fun r s => by
    rw [signTwist_of_homog q (proj_tmul (proj_self r a) (proj_self s b)), signTwist_of_homog q (proj_self r a),
      signTwist_of_homog q (proj_self s b), TensorProduct.smul_tmul_smul, Parity.koszulSign_add_right]
  rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, key]

/-! ### Products of pure tensors -/

/-- The product of two pure tensors `a ⊗ b` and `c ⊗ d`, where `b` has the parity `q` and `c` is arbitrary. The operator
`signTwist q` contains the sign for moving `b` past `c`. The sum is over any interval that contains the support. -/
theorem prod_tmul_signTwist {q : Parity} (n : ℤ) (a c : V) {b : W} (d : W) (hb : proj (𝕜 := R) q b = b) {A B : ℤ}
    (hA : ∀ r : ℤ, r < A → prod (𝕜 := R) r a (signTwist (𝕜 := R) q c) ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0)
    (hB : ∀ r : ℤ, B < r → prod (𝕜 := R) r a (signTwist (𝕜 := R) q c) ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) :
    prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      ∑ r ∈ Finset.Icc A B, prod (𝕜 := R) r a (signTwist (𝕜 := R) q c) ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := by
  have e : ∀ r : ℤ, tensorProdTerm (𝕜 := R) n r a b c d =
      prod (𝕜 := R) r a (signTwist (𝕜 := R) q c) ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := fun r => by
    cases q with
    | even =>
      rw [tensorProdTerm, hb, proj_eq_zero_of_homog (by decide) hb, sub_zero, ← TensorProduct.add_tmul, ← map_add,
        proj_add, VertexAlgebraTools.signTwist_even]
    | odd =>
      rw [tensorProdTerm, hb, proj_eq_zero_of_homog (by decide) hb, zero_sub, signTwist_odd, map_neg,
        LinearMap.neg_apply, TensorProduct.tmul_neg, ← sub_eq_add_neg, ← TensorProduct.sub_tmul, ← map_sub]
  change tensorProd (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = _
  rw [tensorProd_tmul, tensorProdPure_eq_sum_Icc n a b c d (A := A) (B := B)
    (fun r hr => (e r).trans (hA r hr)) (fun r hr => (e r).trans (hB r hr))]
  exact Finset.sum_congr rfl fun r _ => e r

/-- **The product of two pure tensors** `a ⊗ b` and `c ⊗ d`, where `b` and `c` are even or odd:
`(a ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} ∑ᵣ a₍ᵣ₎c ⊗ b₍ₙ₋₁₋ᵣ₎d`. The sum is over any interval that contains the support. -/
theorem prod_tmul_of_homogeneous {p q : Parity} (n : ℤ) (a : V) {c : V} {b : W} (d : W) (hc : proj (𝕜 := R) p c = c)
    (hb : proj (𝕜 := R) q b = b) {A B : ℤ}
    (hA : ∀ r : ℤ, r < A → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0)
    (hB : ∀ r : ℤ, B < r → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) :
    prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) = Parity.koszulSign R q p •
      ∑ r ∈ Finset.Icc A B, prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := by
  have e : ∀ r : ℤ, prod (𝕜 := R) r a (signTwist (𝕜 := R) q c) ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d =
      Parity.koszulSign R q p • (prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d) := fun r => by
    rw [signTwist_of_homog q hc, map_smul, TensorProduct.smul_tmul']
  rw [prod_tmul_signTwist n a c d hb (fun r hr => by rw [e, hA r hr, smul_zero])
    fun r hr => by rw [e, hB r hr, smul_zero], Finset.smul_sum]
  exact Finset.sum_congr rfl fun r _ => e r

/-- The product of two pure tensors, as a sum over any interval that contains the support, if the second factor of the
tensor product has no odd vectors. -/
theorem prod_tmul [AllEven R W] (n : ℤ) (a c : V) (b d : W) {A B : ℤ}
    (hA : ∀ r : ℤ, r < A → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0)
    (hB : ∀ r : ℤ, B < r → prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d = 0) :
    prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      ∑ r ∈ Finset.Icc A B, prod (𝕜 := R) r a c ⊗ₜ[R] prod (𝕜 := R) (n - 1 - r) b d := by
  have h := prod_tmul_signTwist n a c d (AllEven.proj_even_eq (R := R) b) (A := A) (B := B)
  rw [VertexAlgebraTools.signTwist_even] at h
  exact h hA hB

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
  rw [prod_tmul_signTwist n a c d proj_vac (A := n) (B := n)]
  · rw [Finset.Icc_self, Finset.sum_singleton, VertexAlgebraTools.signTwist_even]
    have e : n - 1 - n = -1 := by omega
    rw [e, vac_neg_one]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.tmul_zero]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.tmul_zero]

/-- The modes of `1 ⊗ b`, if `b` has the parity `q`. The operator `signTwist q` contains the sign for moving `b` past
the vector `c`, which is arbitrary. -/
theorem prod_right_signTwist {q : Parity} (n : ℤ) (c : V) {b : W} (d : W) (hb : proj (𝕜 := R) q b = b) :
    prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] b) (c ⊗ₜ[R] d) = signTwist (𝕜 := R) q c ⊗ₜ prod (𝕜 := R) n b d := by
  rw [prod_tmul_signTwist n _ c d hb (A := -1) (B := -1)]
  · rw [Finset.Icc_self, Finset.sum_singleton]
    have e : n - 1 - -1 = n := by omega
    rw [e, vac_neg_one]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.zero_tmul]
  · intro r hr; rw [vac_prod_ne _ _ (by omega), TensorProduct.zero_tmul]

/-- **The modes of `1 ⊗ b`** on `c ⊗ d`, if `b` and `c` are even or odd:
`(1 ⊗ b)₍ₙ₎(c ⊗ d) = (-1)^{|b||c|} c ⊗ b₍ₙ₎d`. -/
theorem prod_right_of_homogeneous {p q : Parity} (n : ℤ) {c : V} {b : W} (d : W) (hc : proj (𝕜 := R) p c = c)
    (hb : proj (𝕜 := R) q b = b) : prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      Parity.koszulSign R q p • (c ⊗ₜ prod (𝕜 := R) n b d) := by
  rw [prod_right_signTwist n c d hb, signTwist_of_homog q hc, TensorProduct.smul_tmul']

/-- The modes of `1 ⊗ b`, if the second factor of the tensor product has no odd vectors. -/
theorem prod_vac_tmul_right [AllEven R W] (n : ℤ) (c : V) (b d : W) :
    prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] b) (c ⊗ₜ[R] d) = c ⊗ₜ prod (𝕜 := R) n b d := by
  rw [prod_right_signTwist n c d (AllEven.proj_even_eq b), VertexAlgebraTools.signTwist_even]

/-- The products of the vectors `1 ⊗ b`. -/
theorem prod_right_vac (n : ℤ) (b d : W) : prod (𝕜 := R) n (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) (vac (𝕜 := R) ⊗ₜ[R] d) =
    vac (𝕜 := R) ⊗ₜ prod (𝕜 := R) n b d := by
  have h : ∀ q, prod (𝕜 := R) n (vac (𝕜 := R) (V := V) ⊗ₜ[R] proj (𝕜 := R) q b) (vac (𝕜 := R) ⊗ₜ[R] d) =
      vac (𝕜 := R) ⊗ₜ prod (𝕜 := R) n (proj (𝕜 := R) q b) d := fun q => by
    rw [prod_right_of_homogeneous n d proj_vac (proj_self q b), Parity.koszulSign_even_right, one_smul]
  rw [← proj_add (𝕜 := R) b]
  simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, h]

/-- `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`. -/
theorem tmul_eq_prod (a : V) (b : W) : a ⊗ₜ[R] b =
    prod (𝕜 := R) (-1) (a ⊗ₜ[R] vac (𝕜 := R)) (vac (𝕜 := R) ⊗ₜ[R] b) := by
  rw [prod_tmul_vac_left, prod_neg_one_vac]

/-- The derivatives of `a ⊗ 1`. -/
theorem iter_T_left (r : ℕ) (a : V) :
    ((T (𝕜 := R))^[r]) (a ⊗ₜ[R] vac (𝕜 := R) (V := W)) =
      ((T (𝕜 := R))^[r]) a ⊗ₜ vac (𝕜 := R) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_tmul, T_vac,
      TensorProduct.tmul_zero, add_zero]

/-- The derivatives of `1 ⊗ b`. -/
theorem iter_T_right (r : ℕ) (b : W) :
    ((T (𝕜 := R))^[r]) (vac (𝕜 := R) (V := V) ⊗ₜ[R] b) =
      vac (𝕜 := R) ⊗ₜ ((T (𝕜 := R))^[r]) b := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T_tmul, T_vac,
      TensorProduct.zero_tmul, zero_add]

/-! ### The inclusions of the factors -/

variable (R V W) in
/-- The inclusion `a ↦ a ⊗ 1`. -/
def tensorInl : VertexAlgHom R V (V ⊗[R] W) :=
  IsVertexHom.toSuperHom (φ := (TensorProduct.mk R V W).flip (vac (𝕜 := R)))
    ⟨rfl, fun n a b => (prod_tmul_vac_left n a b (vac (𝕜 := R))).symm⟩ fun q a => (proj_tmul_vac q a).symm

variable (R V W) in
/-- The inclusion `b ↦ 1 ⊗ b`. -/
def tensorInr : VertexAlgHom R W (V ⊗[R] W) :=
  IsVertexHom.toSuperHom (φ := TensorProduct.mk R V W (vac (𝕜 := R)))
    ⟨rfl, fun n a b => (prod_right_vac n a b).symm⟩ fun q b => (proj_vac_tmul q b).symm

/-- The values of the inclusion of the first factor. -/
@[simp] theorem tensorInl_apply (a : V) : tensorInl R V W a = a ⊗ₜ vac (𝕜 := R) := rfl

/-- The values of the inclusion of the second factor. -/
@[simp] theorem tensorInr_apply (b : W) : tensorInr R V W b = vac (𝕜 := R) ⊗ₜ b := rfl

/-- **Generators of a tensor product.** If the words in the vectors `g i` span `V` and the words in the vectors `h j`
span `W`, then the words in the vectors `g i ⊗ 1` and `1 ⊗ h j` span `V ⊗ W`. -/
theorem allWords_tensor_of {ι κ : Type*} {g : ι → V} {h : κ → W} (hg : allWords R g = ⊤) (hh : allWords R h = ⊤) :
    allWords R (Sum.elim (fun i => g i ⊗ₜ[R] vac (𝕜 := R)) fun j => vac (𝕜 := R) ⊗ₜ h j) = ⊤ := by
  refine top_unique fun x _ => ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    let M := allWords R (Sum.elim (fun i => g i ⊗ₜ[R] vac (𝕜 := R)) fun j => vac (𝕜 := R) ⊗ₜ h j)
    have h1 : allWords R h ≤ M.comap (TensorProduct.mk R V W (vac (𝕜 := R))) :=
      allWords_le (vac_mem_allWords _) fun j r y hy =>
        (congrArg (· ∈ M) (prod_right_vac _ (h j) y)).mp (creation_mem_allWords (Sum.inr j) r hy)
    have h2 : allWords R g ≤ M.comap ((TensorProduct.mk R V W).flip b) :=
      allWords_le (h1 (hh ▸ Submodule.mem_top)) fun i r y hy =>
        (congrArg (· ∈ M) (prod_tmul_vac_left _ (g i) y b)).mp (creation_mem_allWords (Sum.inl i) r hy)
    exact h2 (hg ▸ Submodule.mem_top)
  | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)

/-- The vectors `a ⊗ 1` and `1 ⊗ b` generate `V ⊗ W`. -/
theorem allWords_tensor : allWords R (Sum.elim (fun a : V => a ⊗ₜ[R] vac (𝕜 := R) (V := W))
    fun b : W => vac (𝕜 := R) ⊗ₜ b) = ⊤ :=
  allWords_tensor_of (g := fun a : V => a) (h := fun b : W => b) (top_unique fun a _ => gen_mem_allWords _ a)
    (top_unique fun b _ => gen_mem_allWords _ b)

/-- The even and the odd vectors span the vertex superalgebra. -/
private theorem allWords_proj : allWords R (fun x : Parity × V => proj (𝕜 := R) x.1 x.2) = ⊤ :=
  top_unique fun a _ => proj_add (𝕜 := R) a ▸ add_mem
    (gen_mem_allWords (fun x : Parity × V => proj (𝕜 := R) x.1 x.2) (.even, a))
    (gen_mem_allWords (fun x : Parity × V => proj (𝕜 := R) x.1 x.2) (.odd, a))

/-! ### Homomorphisms out of a tensor product -/

section Hom

variable {S U : Type*} [CommRing S] [Algebra ℚ S] {σ : R →+* S} [AddCommGroup U] [Module S U]
  [VertexSuperAlgebra S U] {φ : V ⊗[R] W →ₛₗ[σ] U}

/-- A linear map out of `V ⊗ W` preserves the parity, if it does so on the vectors `a ⊗ b`, where `a` and `b` are even
or odd. -/
theorem map_proj_of_tmul (h : ∀ {p q : Parity} {a : V} {b : W}, proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b →
      proj (𝕜 := S) (p + q) (φ (a ⊗ₜ b)) = φ (a ⊗ₜ b)) (r : Parity) (x : V ⊗[R] W) :
    φ (proj (𝕜 := R) r x) = proj (𝕜 := S) r (φ x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    have key : ∀ p q, φ (proj (𝕜 := R) r (proj (𝕜 := R) p a ⊗ₜ[R] proj (𝕜 := R) q b)) =
        proj (𝕜 := S) r (φ (proj (𝕜 := R) p a ⊗ₜ[R] proj (𝕜 := R) q b)) := fun p q => by
      have h1 := proj_tmul (R := R) (proj_self (𝕜 := R) p a) (proj_self (𝕜 := R) q b)
      have h2 := h (proj_self (𝕜 := R) p a) (proj_self (𝕜 := R) q b)
      by_cases e : r = p + q
      · rw [e, h1, h2]
      · rw [proj_eq_zero_of_homog e h1, proj_eq_zero_of_homog e h2, map_zero]
    rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, key]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **A criterion for homomorphisms.** A linear map `φ` out of `V ⊗ W` is a homomorphism, if it preserves the parity and
the vacuum, and if for vectors that are even or odd
`φ(a₍ₙ₎c ⊗ d) = φ(a ⊗ 1)₍ₙ₎φ(c ⊗ d)` and `φ(c ⊗ b₍ₙ₎d) = (-1)^{|b||c|} φ(1 ⊗ b)₍ₙ₎φ(c ⊗ d)`. -/
theorem isVertexHom_of_tensor_of_homogeneous
    (hp : ∀ (q : Parity) (x : V ⊗[R] W), φ (proj (𝕜 := R) q x) = proj (𝕜 := S) q (φ x))
    (hvac : φ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := S))
    (hl : ∀ (n : ℤ) {p q : Parity} {a c : V} (d : W), proj (𝕜 := R) p a = a → proj (𝕜 := R) q c = c →
      φ (prod (𝕜 := R) n a c ⊗ₜ d) = prod (𝕜 := S) n (φ (a ⊗ₜ vac (𝕜 := R))) (φ (c ⊗ₜ d)))
    (hr : ∀ (n : ℤ) {p q : Parity} {c : V} {b : W} (d : W), proj (𝕜 := R) p c = c → proj (𝕜 := R) q b = b →
      φ (c ⊗ₜ prod (𝕜 := R) n b d) =
        Parity.koszulSign S q p • prod (𝕜 := S) n (φ (vac (𝕜 := R) ⊗ₜ b)) (φ (c ⊗ₜ d))) : IsVertexHom φ := by
  let g : Parity × V ⊕ Parity × W → V ⊗[R] W :=
    Sum.elim (fun x => proj (𝕜 := R) x.1 x.2 ⊗ₜ vac (𝕜 := R)) fun x => vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) x.1 x.2
  refine isVertexHom_of_modes_of_homogeneous (g := g) (g' := fun i => φ (g i))
    (allWords_tensor_of allWords_proj allWords_proj) (fun i => ?_) hvac fun i n v => ?_
  · have h : ∃ q, proj (𝕜 := R) q (g i) = g i := by
      rcases i with ⟨q, a⟩ | ⟨q, b⟩
      · exact ⟨q, proj_proj_tmul_vac q a⟩
      · exact ⟨q, proj_vac_tmul_proj q b⟩
    exact h.imp fun q hq => ⟨hq, by rw [← hp, hq]⟩
  · induction v using TensorProduct.inductionOn with
    | tmul c d =>
      have key : ∀ p, φ (prod (𝕜 := R) n (g i) (proj (𝕜 := R) p c ⊗ₜ d)) =
          prod (𝕜 := S) n (φ (g i)) (φ (proj (𝕜 := R) p c ⊗ₜ d)) := fun p => by
        rcases i with ⟨q, a⟩ | ⟨q, b⟩
        · exact (congrArg φ (prod_tmul_vac_left n _ _ d)).trans (hl n d (proj_self q a) (proj_self p c))
        · refine (congrArg φ (prod_right_of_homogeneous n d (proj_self p c) (proj_self q b))).trans ?_
          rw [map_smulₛₗ, LinearOPE.map_koszulSign, hr n d (proj_self p c) (proj_self q b), smul_smul,
            Parity.koszulSign_mul_self, one_smul]
          rfl
      rw [← proj_add (𝕜 := R) c]
      simp only [TensorProduct.add_tmul, map_add, key]
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- For algebras without odd vectors, a linear map out of `V ⊗ W` is a homomorphism if it preserves the vacuum and
intertwines the modes of `a ⊗ 1` and of `1 ⊗ b`. -/
theorem isVertexHom_of_tensor [AllEven R V] [AllEven R W] [AllEven S U]
    (hvac : φ (vac (𝕜 := R) ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := S))
    (hl : ∀ (n : ℤ) (a c : V) (d : W), φ (prod (𝕜 := R) n a c ⊗ₜ d) =
      prod (𝕜 := S) n (φ (a ⊗ₜ vac (𝕜 := R))) (φ (c ⊗ₜ d)))
    (hr : ∀ (n : ℤ) (b d : W) (c : V), φ (c ⊗ₜ prod (𝕜 := R) n b d) =
      prod (𝕜 := S) n (φ (vac (𝕜 := R) ⊗ₜ b)) (φ (c ⊗ₜ d))) : IsVertexHom φ := by
  refine isVertexHom_of_tensor_of_homogeneous (AllEven.map_proj φ) hvac (fun n _ _ a c d _ _ => hl n a c d)
    fun n p q c b d _ hb => ?_
  cases q with
  | even => rw [Parity.koszulSign_even_left, one_smul, hr]
  | odd =>
    obtain rfl : b = 0 := hb.symm.trans (AllEven.odd_eq_zero b)
    simp only [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero, smul_zero]

variable {V' W' : Type*} [AddCommGroup V'] [Module S V'] [VertexSuperAlgebra S V'] [AddCommGroup W']
  [Module S W'] [VertexSuperAlgebra S W'] {f : V →ₛₗ[σ] V'} {g : W →ₛₗ[σ] W'}

/-- The tensor product of two maps that preserve the parity preserves the parity. -/
theorem tensorMap_proj (hf : ∀ (q : Parity) (a : V), f (proj (𝕜 := R) q a) = proj (𝕜 := S) q (f a))
    (hg : ∀ (q : Parity) (b : W), g (proj (𝕜 := R) q b) = proj (𝕜 := S) q (g b)) (q : Parity) (x : V ⊗[R] W) :
    TensorProduct.map f g (proj (𝕜 := R) q x) = proj (𝕜 := S) q (TensorProduct.map f g x) :=
  map_proj_of_tmul (fun ha hb => by
    rw [TensorProduct.map_tmul]; exact proj_tmul (by rw [← hf, ha]) (by rw [← hg, hb])) q x

/-- **The tensor product of two homomorphisms** that preserve the parity and are semilinear over the same ring map. -/
theorem IsVertexHom.superTensor (hf : IsVertexHom f) (hg : IsVertexHom g)
    (hf' : ∀ (q : Parity) (a : V), f (proj (𝕜 := R) q a) = proj (𝕜 := S) q (f a))
    (hg' : ∀ (q : Parity) (b : W), g (proj (𝕜 := R) q b) = proj (𝕜 := S) q (g b)) :
    IsVertexHom (TensorProduct.map f g) := by
  refine isVertexHom_of_tensor_of_homogeneous (tensorMap_proj hf' hg') ?_ (fun n _ _ a c d _ _ => ?_)
    fun n p q c b d hc hb => ?_
  · rw [TensorProduct.map_tmul, hf.map_vac, hg.map_vac]; rfl
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hf.map_prod,
      hg.map_vac, prod_tmul_vac_left]
  · rw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, hg.map_prod, hf.map_vac,
      prod_right_of_homogeneous n (g d) (p := p) (q := q) (by rw [← hf', hc]) (by rw [← hg', hb]), smul_smul,
      Parity.koszulSign_mul_self, one_smul]

/-- The tensor product of two homomorphisms that are semilinear over the same ring map, for algebras without odd
vectors. -/
theorem IsVertexHom.tensor [AllEven R V] [AllEven R W] [AllEven S V'] [AllEven S W'] (hf : IsVertexHom f)
    (hg : IsVertexHom g) : IsVertexHom (TensorProduct.map f g) :=
  hf.superTensor hg (AllEven.map_proj f) (AllEven.map_proj g)

end Hom

section Linear

variable {V' W' U : Type*} [AddCommGroup V'] [Module R V'] [VertexSuperAlgebra R V'] [AddCommGroup W']
  [Module R W'] [VertexSuperAlgebra R W'] [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]

/-- The values of the composition of two homomorphisms. -/
theorem hom_comp_apply (g : VertexAlgHom R V' W') (f : VertexAlgHom R V V') (a : V) :
    (g.comp f) a = g (f a) := rfl

/-- The values of the identity as a homomorphism. -/
theorem hom_id_apply (a : V) : VertexAlgHom.id (𝕜 := R) V a = a := rfl

/-- The tensor product of two homomorphisms. -/
def tensorHom (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') :
    VertexAlgHom R (V ⊗[R] W) (V' ⊗[R] W') :=
  ((isVertexHom_of_hom f).superTensor (isVertexHom_of_hom g) f.map_proj' g.map_proj').toSuperHom
    (tensorMap_proj f.map_proj' g.map_proj')

/-- The value of the tensor product of two homomorphisms on `a ⊗ b`. -/
@[simp] theorem tensorHom_tmul (f : VertexAlgHom R V V') (g : VertexAlgHom R W W') (a : V) (b : W) :
    tensorHom f g (a ⊗ₜ b) = f a ⊗ₜ g b := rfl

/-! ### Associativity and exchange of the factors -/

variable (R V W U) in
/-- The vectors `(a ⊗ 1) ⊗ 1`, `(1 ⊗ b) ⊗ 1` and `(1 ⊗ 1) ⊗ c`, where `a`, `b` and `c` are even or odd. -/
private def tripleGen : (Parity × V ⊕ Parity × W) ⊕ Parity × U → (V ⊗[R] W) ⊗[R] U :=
  Sum.elim (fun i => Sum.elim (fun x : Parity × V => proj (𝕜 := R) x.1 x.2 ⊗ₜ[R] vac (𝕜 := R))
    (fun x : Parity × W => vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) x.1 x.2) i ⊗ₜ[R] vac (𝕜 := R))
    fun x : Parity × U => vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) x.1 x.2

/-- The associativity isomorphism intertwines the modes of these vectors. -/
private theorem assoc_prod (i : (Parity × V ⊕ Parity × W) ⊕ Parity × U) (n : ℤ) (v : (V ⊗[R] W) ⊗[R] U) :
    TensorProduct.assoc R V W U (prod (𝕜 := R) n (tripleGen R V W U i) v) =
      prod (𝕜 := R) n (TensorProduct.assoc R V W U (tripleGen R V W U i)) (TensorProduct.assoc R V W U v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul v u =>
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | tmul v w =>
      rcases i with (⟨q, a⟩ | ⟨q, b⟩) | ⟨q, c⟩
      · change TensorProduct.assoc R V W U (prod (𝕜 := R) n ((proj (𝕜 := R) q a ⊗ₜ[R] vac (𝕜 := R)) ⊗ₜ[R] vac (𝕜 := R))
          ((v ⊗ₜ[R] w) ⊗ₜ[R] u)) = prod (𝕜 := R) n (proj (𝕜 := R) q a ⊗ₜ[R] vac (𝕜 := R)) (v ⊗ₜ[R] (w ⊗ₜ[R] u))
        rw [prod_tmul_vac_left, prod_tmul_vac_left, prod_tmul_vac_left]
        rfl
      · change TensorProduct.assoc R V W U (prod (𝕜 := R) n ((vac (𝕜 := R) ⊗ₜ[R] proj (𝕜 := R) q b) ⊗ₜ[R] vac (𝕜 := R))
          ((v ⊗ₜ[R] w) ⊗ₜ[R] u)) =
          prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] (proj (𝕜 := R) q b ⊗ₜ[R] vac (𝕜 := R))) (v ⊗ₜ[R] (w ⊗ₜ[R] u))
        rw [prod_tmul_vac_left, prod_right_signTwist n v w (proj_self q b),
          prod_right_signTwist n v _ (proj_proj_tmul_vac q b), prod_tmul_vac_left]
        rfl
      · change TensorProduct.assoc R V W U (prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] proj (𝕜 := R) q c)
          ((v ⊗ₜ[R] w) ⊗ₜ[R] u)) =
          prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] (vac (𝕜 := R) ⊗ₜ[R] proj (𝕜 := R) q c)) (v ⊗ₜ[R] (w ⊗ₜ[R] u))
        rw [prod_right_signTwist n _ u (proj_self q c), signTwist_tmul,
          prod_right_signTwist n v _ (proj_vac_tmul_proj q c), prod_right_signTwist n w u (proj_self q c)]
        rfl

/-- These vectors and their images are even or odd. -/
private theorem tripleGen_homog (i : (Parity × V ⊕ Parity × W) ⊕ Parity × U) :
    ∃ q, proj (𝕜 := R) q (tripleGen R V W U i) = tripleGen R V W U i ∧
      proj (𝕜 := R) q (TensorProduct.assoc R V W U (tripleGen R V W U i)) =
        TensorProduct.assoc R V W U (tripleGen R V W U i) := by
  rcases i with (⟨q, a⟩ | ⟨q, b⟩) | ⟨q, c⟩
  · exact ⟨q, (proj_tmul_vac q _).trans (congrArg (· ⊗ₜ vac (𝕜 := R)) (proj_proj_tmul_vac q a)),
      proj_proj_tmul_vac q a⟩
  · exact ⟨q, (proj_tmul_vac q _).trans (congrArg (· ⊗ₜ vac (𝕜 := R)) (proj_vac_tmul_proj q b)),
      (proj_vac_tmul q _).trans (congrArg (vac (𝕜 := R) ⊗ₜ ·) (proj_proj_tmul_vac q b))⟩
  · exact ⟨q, proj_vac_tmul_proj q c,
      (proj_vac_tmul q _).trans (congrArg (vac (𝕜 := R) ⊗ₜ ·) (proj_vac_tmul_proj q c))⟩

/-- These vectors generate the tensor product. -/
private theorem allWords_tripleGen : allWords R (tripleGen R V W U) = ⊤ :=
  allWords_tensor_of (allWords_tensor_of allWords_proj allWords_proj) allWords_proj

/-- The associativity isomorphism preserves the vacuum and all products. -/
private theorem assoc_isVertexHom : IsVertexHom (TensorProduct.assoc R V W U).toLinearMap :=
  isVertexHom_of_modes_of_homogeneous allWords_tripleGen tripleGen_homog rfl assoc_prod

variable (R V W U) in
/-- **Associativity of the tensor product**: the isomorphism `(a ⊗ b) ⊗ c ↦ a ⊗ (b ⊗ c)`. -/
def tensorAssoc : VertexAlgHom R ((V ⊗[R] W) ⊗[R] U) (V ⊗[R] (W ⊗[R] U)) :=
  IsVertexHom.toSuperHom (φ := (TensorProduct.assoc R V W U).toLinearMap) (by exact assoc_isVertexHom)
    (by exact assoc_isVertexHom.map_proj_of_words allWords_tripleGen tripleGen_homog)

/-- The value of the associativity isomorphism on `(a ⊗ b) ⊗ c`. -/
@[simp] theorem tensorAssoc_tmul (a : V) (b : W) (c : U) :
    tensorAssoc R V W U ((a ⊗ₜ b) ⊗ₜ c) = a ⊗ₜ (b ⊗ₜ c) := rfl

variable (R V W) in
/-- The linear map `a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a`, for vectors `a` and `b` that are even or odd. -/
def superTensorCommLinear : V ⊗[R] W →ₗ[R] W ⊗[R] V := (TensorProduct.comm R V W).toLinearMap ∘ₗ
  (TensorProduct.map (proj (𝕜 := R) .even) .id + TensorProduct.map (proj (𝕜 := R) .odd) (signTwist .odd))

/-- The value for a vector `a` of the parity `p`. -/
private theorem superTensorCommLinear_tmul {p : Parity} {a : V} (b : W) (ha : proj (𝕜 := R) p a = a) :
    superTensorCommLinear R V W (a ⊗ₜ b) = signTwist (𝕜 := R) p b ⊗ₜ a := by
  change TensorProduct.comm R V W (proj (𝕜 := R) .even a ⊗ₜ b + proj (𝕜 := R) .odd a ⊗ₜ signTwist (𝕜 := R) .odd b) = _
  cases p with
  | even =>
      rw [ha, proj_eq_zero_of_homog (by decide) ha, TensorProduct.zero_tmul, add_zero,
        VertexAlgebraTools.signTwist_even]; rfl
  | odd => rw [ha, proj_eq_zero_of_homog (by decide) ha, TensorProduct.zero_tmul, zero_add]; rfl

/-- The value for vectors `a` and `b` of the parities `p` and `q`. -/
private theorem superTensorCommLinear_of_homogeneous {p q : Parity} {a : V} {b : W} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) : superTensorCommLinear R V W (a ⊗ₜ b) = Parity.koszulSign R p q • (b ⊗ₜ a) := by
  rw [superTensorCommLinear_tmul b ha, signTwist_of_homog p hb, TensorProduct.smul_tmul']

/-- This map preserves the parity. -/
private theorem superTensorCommLinear_proj : ∀ (q : Parity) (x : V ⊗[R] W),
    superTensorCommLinear R V W (proj (𝕜 := R) q x) = proj (𝕜 := R) q (superTensorCommLinear R V W x) :=
  map_proj_of_tmul fun ha hb => by
    rw [superTensorCommLinear_of_homogeneous ha hb, map_smul, Parity.add_comm, proj_tmul hb ha]

variable (R V W) in
/-- **The exchange of the factors of a tensor product** of vertex superalgebras: the homomorphism
`a ⊗ b ↦ (-1)^{|a||b|} b ⊗ a`, for vectors `a` and `b` that are even or odd. -/
def superTensorComm : VertexAlgHom R (V ⊗[R] W) (W ⊗[R] V) :=
  IsVertexHom.toSuperHom (φ := superTensorCommLinear R V W) (by
    refine isVertexHom_of_tensor_of_homogeneous superTensorCommLinear_proj ?_ (fun n p q a c d ha hc => ?_)
      fun n p q c b d hc hb => ?_
    · rw [superTensorCommLinear_of_homogeneous proj_vac proj_vac, Parity.koszulSign_even_left, one_smul]
      rfl
    · rw [superTensorCommLinear_tmul d (isHomog_prod n ha hc), superTensorCommLinear_of_homogeneous ha proj_vac,
        superTensorCommLinear_tmul d hc, Parity.koszulSign_even_right, one_smul, prod_right_signTwist n _ c ha,
        VertexAlgebraTools.signTwist_signTwist]
    · rw [superTensorCommLinear_tmul _ hc, superTensorCommLinear_of_homogeneous proj_vac hb,
        superTensorCommLinear_tmul d hc, Parity.koszulSign_even_left, one_smul, prod_tmul_vac_left, signTwist_prod p hb,
        Parity.koszulSign_comm, TensorProduct.smul_tmul']) (by exact superTensorCommLinear_proj)

/-- The value of the exchange of the factors on `a ⊗ b`, if `a` and `b` are even or odd. -/
theorem superTensorComm_tmul {p q : Parity} {a : V} {b : W} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) : superTensorComm R V W (a ⊗ₜ b) = Parity.koszulSign R p q • (b ⊗ₜ a) :=
  superTensorCommLinear_of_homogeneous ha hb

variable (R V W) in
/-- **The exchange of the factors of a tensor product**, `a ⊗ b ↦ b ⊗ a`, for algebras without odd vectors. -/
def tensorComm [AllEven R V] [AllEven R W] : VertexAlgHom R (V ⊗[R] W) (W ⊗[R] V) :=
  IsVertexHom.toHom (φ := (TensorProduct.comm R V W).toLinearMap) <| by
    refine isVertexHom_of_tensor rfl (fun n a c d => ?_) fun n b d c => ?_
    · change d ⊗ₜ[R] prod (𝕜 := R) n a c = prod (𝕜 := R) n (vac (𝕜 := R) ⊗ₜ[R] a) (d ⊗ₜ[R] c)
      rw [prod_vac_tmul_right]
    · change prod (𝕜 := R) n b d ⊗ₜ[R] c = prod (𝕜 := R) n (b ⊗ₜ[R] vac (𝕜 := R)) (d ⊗ₜ[R] c)
      rw [prod_tmul_vac_left]

/-- The value of the exchange of the factors on `a ⊗ b`, for algebras without odd vectors. -/
@[simp] theorem tensorComm_tmul [AllEven R V] [AllEven R W] (a : V) (b : W) :
    tensorComm R V W (a ⊗ₜ b) = b ⊗ₜ a := rfl

end Linear

end VertexAlgebraTools

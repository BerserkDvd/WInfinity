module

public import VertexAlgebraTools.Modules.SignOperators
public import VertexAlgebraTools.Constructions.TensorSubspaces
public import VertexAlgebraTools.Constructions.SuperTensorHomomorphisms
public import VertexAlgebraTools.Modules.OverTensorProducts

import Mathlib.Algebra.FiniteSupport.Basic

/-!
# Tensor products of modules over vertex superalgebras

Let `V` and `W` be vertex superalgebras, `M` a module over `V` and `N` a module over `W`. This file constructs the
module `M ⊗ N` over `V ⊗ W`. The action contains the signs that arise if an odd element of `W` is moved past an odd
vector of `M`. A parity of the vectors is not part of the structure `VertexSuperModule`, so it has to be given, in the
form of a sign operator `σ` of `M`, that is `x ↦ (-1)^{|x|} x` (`ModuleSign`).

* `VertexSuperModule.tensor`: **the tensor product.** For homogeneous `b` the action is
  `(a ⊗ b)₍ₙ₎(x ⊗ y) = ∑ᵢ a₍ᵢ₎σ^{|b|}x ⊗ b₍ₙ₋ᵢ₋₁₎y` (`tensor_act_tmul`).
* `tensor_act_inl`, `tensor_act_inr`: the modes of `a ⊗ 1` are `a₍ₙ₎ ⊗ 1`, and the modes of `1 ⊗ b` are
  `σ^{|b|} ⊗ b₍ₙ₎`.
* `tensor_act_mem`: if two subspaces of `M` and `N` are stable under all modes, and the first one also under `σ`, then
  their tensor product is stable under all modes.
* `tensor_act_map`: **functoriality.** Let `f : V → V₁` and `h : W → W₁` be homomorphisms of vertex superalgebras, and
  let `θ : M → M₁` and `κ : N → N₁` be linear maps to modules over `V₁` and `W₁` with `θ(a₍ₙ₎x) = f(a)₍ₙ₎θ(x)` and
  `κ(b₍ₙ₎y) = h(b)₍ₙ₎κ(y)`. If `θ` commutes with the sign operators, then `(θ ⊗ κ)(u₍ₙ₎z) = ((f ⊗ h)(u))₍ₙ₎(θ ⊗ κ)(z)`
  for all `u ∈ V ⊗ W` and `z ∈ M ⊗ N`.
* `tensor_adjoint_act`: the tensor product of the adjoint modules of `V` and `W` is the adjoint module of the vertex
  superalgebra `V ⊗ W`.

* `ModuleSign.tensor`: if `N` has a sign operator `σ'` as well, then `σ ⊗ σ'` is a sign operator of `M ⊗ N`.
* `map_act_of_inl_inr`: a linear map between two modules over `V ⊗ W` is a homomorphism, if it commutes with the modes
  of the vectors `a ⊗ 1` and `1 ⊗ b`.
* `tensor_act_superTensorHom`: if two even vertex algebras act on `M` and `N` through homomorphisms to `V` and `W`, then
  their tensor product acts on `M ⊗ N` as on a tensor product of modules over even vertex algebras, without signs.

*Proof.* As for even vertex algebras (`VertexAlgebraTools.Modules.TensorProducts`) the Borcherds identity of `M ⊗ N` for
pure tensors follows from the identities of `M` and `N`, because products of families that satisfy the identity satisfy
it (`ModeFamily.borcherds_conv`). The signs agree, since `(-1)^{(p+q)(p'+q')}` is the product of the signs `(-1)^{pp'}`,
`(-1)^{pq'}`, `(-1)^{qp'}` and `(-1)^{qq'}`. In `tensor_act_map` and `tensor_adjoint_act` both sides are the same sums
over the modes of the factors, if one applies them to pure tensors.

*Sources.* For vertex operator superalgebras this is Lemma 3.1 of Dong, Ng and Ren, *Vertex operator superalgebras and
16-fold way*, arXiv:2001.00365v1. Without a grading see Rosellen, *A Course in Vertex Algebra*,
arXiv:math/0607270v1, Section 4.3.5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra ModeFamily
open scoped TensorProduct

namespace VertexSuperModule.TensorAux

variable {R V W M N : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {S : VertexSuperModule R V M} (σ : ModuleSign S) (S' : VertexSuperModule R W N)

/-- The operators `a₍ₙ₎σ^q`. -/
def twist (q : Parity) (n : ℤ) : V →ₗ[R] Module.End R M := (LinearMap.lcomp R M (σ.pow q)).comp (S.act n)

/-- The operators `(b_q)₍ₙ₎`, where `b_q` is the part of `b` with the parity `q`. -/
def part (q : Parity) (n : ℤ) : W →ₗ[R] Module.End R N := (S'.act n).comp (proj (𝕜 := R) q)

/-- The modes with large index annihilate a given vector. -/
theorem twist_trunc (q : Parity) (a : V) (v : M) :
    ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → twist σ q n a v = 0 := S.truncation a (σ.pow q v)

/-- The modes with large index annihilate a given vector. -/
theorem part_trunc (q : Parity) (b : W) (x : N) : ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → part S' q n b x = 0 :=
  S'.truncation (proj (𝕜 := R) q b) x

/-- The action of `V ⊗ W` on `M ⊗ N`. -/
def tensorAct (n : ℤ) : V ⊗[R] W →ₗ[R] Module.End R (M ⊗[R] N) :=
  convAct (twist_trunc σ .even) (part_trunc S' .even) n + convAct (twist_trunc σ .odd) (part_trunc S' .odd) n

/-- The action on pure tensors with homogeneous `b`, as a sum over all integers. -/
private theorem tensorAct_tmul (n : ℤ) (a : V) {q : Parity} {b : W} (hb : proj (𝕜 := R) q b = b) (m : M) (x : N) :
    tensorAct σ S' n (a ⊗ₜ b) (m ⊗ₜ x) = ∑ᶠ i : ℤ, S.act i a (σ.pow q m) ⊗ₜ[R] S'.act (n - i - 1) b x := by
  have h : ∀ r, convAct (twist_trunc σ r) (part_trunc S' r) n (a ⊗ₜ b) (m ⊗ₜ x) =
      ∑ᶠ i : ℤ, S.act i a (σ.pow r m) ⊗ₜ[R] S'.act (n - i - 1) (proj (𝕜 := R) r b) x := fun r =>
    convAct_tmul _ _ n a b m x
  have h0 : ∀ r, r ≠ q → convAct (twist_trunc σ r) (part_trunc S' r) n (a ⊗ₜ b) (m ⊗ₜ x) = 0 := fun r hr => by
    rw [h, proj_eq_zero_of_homog hr hb]
    exact finsum_eq_zero_of_forall_eq_zero fun i => by rw [map_zero, LinearMap.zero_apply, TensorProduct.tmul_zero]
  rw [tensorAct, LinearMap.add_apply, LinearMap.add_apply]
  cases q
  · rw [h0 .odd (by decide), add_zero, h, hb]
  · rw [h0 .even (by decide), zero_add, h, hb]

/-- The products of `V ⊗ W` on homogeneous pure tensors, as a sum over all integers. -/
theorem prod_tmul_finsum (n : ℤ) (a : V) {q p' : Parity} {b : W} (hb : proj (𝕜 := R) q b = b) {c : V}
    (hc : proj (𝕜 := R) p' c = c) (d : W) : prod (𝕜 := R) n (a ⊗ₜ[R] b) (c ⊗ₜ[R] d) =
      Parity.koszulSign R q p' • ∑ᶠ i, prod (𝕜 := R) i a c ⊗ₜ[R] prod (𝕜 := R) (n - i - 1) b d := by
  obtain ⟨C, hC⟩ := VertexSuperAlgebra.truncation (𝕜 := R) a c
  obtain ⟨D, hD⟩ := VertexSuperAlgebra.truncation (𝕜 := R) b d
  have h : ∀ i, tensorProdTerm (𝕜 := R) n i a b c d = Parity.koszulSign R q p' •
      (prod (𝕜 := R) i a c ⊗ₜ[R] prod (𝕜 := R) (n - i - 1) b d) := fun i => by
    rw [tensorProdTerm_homog n i hb hc, sub_right_comm]
  have h1 : ∀ i : ℤ, i < n - 1 - D → prod (𝕜 := R) i a c ⊗ₜ[R] prod (𝕜 := R) (n - i - 1) b d = 0 := fun i hi => by
    rw [hD _ (by omega), TensorProduct.tmul_zero]
  have h2 : ∀ i : ℤ, C < i → prod (𝕜 := R) i a c ⊗ₜ[R] prod (𝕜 := R) (n - i - 1) b d = 0 := fun i hi => by
    rw [hC _ (by omega), TensorProduct.zero_tmul]
  change tensorProdPure (𝕜 := R) n a b c d = _
  rw [tensorProdPure_eq_sum_Icc n a b c d (A := n - 1 - D) (B := C) (fun i hi => by rw [h, h1 i hi, smul_zero])
    (fun i hi => by rw [h, h2 i hi, smul_zero]), Finset.sum_congr rfl fun i _ => h i, ← Finset.smul_sum]
  refine congrArg _ (finsum_eq_finsetSum_of_support_subset _ fun i hi => ?_).symm
  rw [Finset.coe_Icc, Set.mem_Icc]
  exact ⟨not_lt.mp fun hc => hi (h1 i hc), not_lt.mp fun hc => hi (h2 i hc)⟩

/-- The Borcherds identity of a module, as a relation between three families of vectors. -/
private theorem borcherds_family (S : VertexSuperModule R V M) {p q : Parity} {a b : V} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) (v : M) : Borcherds R (fun q p => S.act p a (S.act q b v))
      (fun i j => Parity.koszulSign R p q • S.act j b (S.act i a v))
      (fun k q => S.act q (prod (𝕜 := R) k a b) v) := by
  refine (borcherds_iff _ (truncated_act_act S.truncation a b v) ?_).mpr fun m n k => ?_
  · obtain ⟨⟨C, hC⟩, h⟩ := truncated_act_act S.truncation b a v
    refine ⟨⟨C, fun i j hi => by rw [hC i j hi, smul_zero]⟩, fun D => ?_⟩
    obtain ⟨E, hE⟩ := h D
    exact ⟨E, fun i j hi hj => by rw [hE i j hi hj, smul_zero]⟩
  · simp only [smul_smul]
    exact S.borcherds v m n k ha hb

/-- The vectors `(a ⊗ b)₍ₚ₎((c ⊗ d)₍q₎(m ⊗ x))` are the products of the families of `M` and `N`. -/
private theorem tensorAct_tensorAct (a : V) {c : V} {b d : W} {p' q q' : Parity} (hb : proj (𝕜 := R) q b = b)
    (hc : proj (𝕜 := R) p' c = c) (hd : proj (𝕜 := R) q' d = d) (m : M) (x : N) :
    (fun j i => tensorAct σ S' i (a ⊗ₜ b) (tensorAct σ S' j (c ⊗ₜ d) (m ⊗ₜ x))) =
      conv (TensorProduct.mk R M N)
        (fun j i => S.act i a (S.act j c (Parity.koszulSign R p' q • σ.pow (q + q') m)))
        (fun j i => S'.act i b (S'.act j d x)) := by
  funext j i
  rw [tensorAct_tmul σ S' j c hd, finsum_tmul (fun r => S.act r c (σ.pow q' m)) (fun r => S'.act r d x),
    map_finsum _ (tmul_support (S.truncation c _) (S'.truncation d x) j), conv, finsum_curry _
      (conv_support _ (truncated_act_act S.truncation a c _) (truncated_act_act S'.truncation b d x) j i)]
  refine finsum_congr fun r => ?_
  rw [tensorAct_tmul σ S' i a hb, finsum_tmul (fun s => S.act s a (σ.pow q (S.act (j - 1 - r) c (σ.pow q' m))))
    (fun s => S'.act s b (S'.act r d x))]
  refine finsum_congr fun s => ?_
  rw [σ.pow_act q _ hc, σ.pow_pow, ← map_smul]
  rfl

/-- The vectors `((a ⊗ b)₍ₖ₎(c ⊗ d))₍q₎(m ⊗ x)` are the products of the families of `M` and `N`. -/
private theorem tensorAct_prod (a : V) {c : V} {b d : W} {p' q q' : Parity} (hb : proj (𝕜 := R) q b = b)
    (hc : proj (𝕜 := R) p' c = c) (hd : proj (𝕜 := R) q' d = d) (m : M) (x : N) :
    (fun k j => tensorAct σ S' j (prod (𝕜 := R) k (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) (m ⊗ₜ x)) =
      conv (TensorProduct.mk R M N)
        (fun k j => S.act j (prod (𝕜 := R) k a c) (Parity.koszulSign R p' q • σ.pow (q + q') m))
        (fun k j => S'.act j (prod (𝕜 := R) k b d) x) := by
  funext k j
  have h1 := VertexSuperAlgebra.truncation (𝕜 := R) a c
  have h2 := VertexSuperAlgebra.truncation (𝕜 := R) b d
  have h3 := tmul_support (R := R) h1 h2 k
  rw [prod_tmul_finsum k a hb hc d, finsum_tmul (fun i => prod (𝕜 := R) i a c) (fun i => prod (𝕜 := R) i b d), map_smul,
    LinearMap.smul_apply, ← LinearMap.flip_apply, map_finsum _ h3, smul_finsum' _ (h3.fun_comp (map_zero _)), conv,
    finsum_curry _ (conv_support _ (truncated_act_prod S.truncation h1 _) (truncated_act_prod S'.truncation h2 x) k j)]
  · refine finsum_congr fun i => ?_
    have h4 : proj (𝕜 := R) (q + q') (prod (𝕜 := R) i b d) = prod (𝕜 := R) i b d := by
      have h := proj_prod (𝕜 := R) i q q' b d
      rwa [hb, hd] at h
    rw [LinearMap.flip_apply, tensorAct_tmul σ S' j _ h4,
      finsum_tmul (fun s => S.act s (prod (𝕜 := R) (k - 1 - i) a c) (σ.pow (q + q') m))
        (fun s => S'.act s (prod (𝕜 := R) i b d) x),
      smul_finsum' _ (tmul_support (S.truncation _ _) (S'.truncation _ _) j)]
    refine finsum_congr fun s => ?_
    rw [map_smul, Parity.koszulSign_comm]
    rfl

/-- The modes of `a ⊗ 1` act on the first factor. -/
private theorem tensorAct_inl (n : ℤ) (a : V) (m : M) (x : N) :
    tensorAct σ S' n (a ⊗ₜ vac (𝕜 := R)) (m ⊗ₜ x) = S.act n a m ⊗ₜ x := by
  rw [tensorAct_tmul σ S' n a (proj_vac (𝕜 := R)), finsum_eq_single _ n fun i hi => by
    rw [S'.vac_ne _ _ (by omega), TensorProduct.tmul_zero]]
  have e : n - n - 1 = -1 := by ring
  rw [e, S'.vac_neg_one]
  rfl

/-- The modes of `1 ⊗ b` act on the second factor, up to the sign operator. -/
private theorem tensorAct_inr (n : ℤ) {q : Parity} {b : W} (hb : proj (𝕜 := R) q b = b) (m : M) (x : N) :
    tensorAct σ S' n (vac (𝕜 := R) ⊗ₜ b) (m ⊗ₜ x) = σ.pow q m ⊗ₜ S'.act n b x := by
  rw [tensorAct_tmul σ S' n _ hb, finsum_eq_single _ (-1) fun i hi => by
    rw [S.vac_ne _ _ hi, TensorProduct.zero_tmul]]
  have e : n - -1 - 1 = n := by ring
  rw [e, S.vac_neg_one]

/-- The modes with large index annihilate a given vector. -/
private theorem tensorAct_truncation (u : V ⊗[R] W) (v : M ⊗[R] N) :
    ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → tensorAct σ S' n u v = 0 := by
  -- the sum of two vectors
  have hadd : ∀ {f g : ℤ → M ⊗[R] N}, (∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → f n = 0) →
      (∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → g n = 0) → ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → f n + g n = 0 := by
    rintro f g ⟨C, hC⟩ ⟨D, hD⟩
    exact ⟨C + D, fun n hn => by rw [hC n (by omega), hD n (by omega), add_zero]⟩
  -- pure tensors with a homogeneous second factor
  have h : ∀ (a : V) (q : Parity) (b : W) (v : M ⊗[R] N),
      ∃ C : ℕ, ∀ n : ℤ, (C : ℤ) ≤ n → tensorAct σ S' n (a ⊗ₜ proj (𝕜 := R) q b) v = 0 := fun a q b v => by
    induction v using TensorProduct.inductionOn with
    | tmul m x =>
      obtain ⟨C, hC⟩ := S.truncation a (σ.pow q m)
      obtain ⟨D, hD⟩ := S'.truncation (proj (𝕜 := R) q b) x
      refine ⟨C + D, fun n hn => ?_⟩
      rw [tensorAct_tmul σ S' n a (proj_self (𝕜 := R) q b)]
      refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      rcases le_or_gt (C : ℤ) i with hi | hi
      · rw [hC i hi, TensorProduct.zero_tmul]
      · rw [hD (n - i - 1) (by omega), TensorProduct.tmul_zero]
    | add v w hv hw => simpa only [map_add] using hadd hv hw
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← proj_add (𝕜 := R) b]
    simpa only [TensorProduct.tmul_add, map_add, LinearMap.add_apply] using hadd (h a .even b v) (h a .odd b v)
  | add u w hu hw => simpa only [map_add, LinearMap.add_apply] using hadd hu hw

/-- The homogeneous pure tensors, a spanning set of `V ⊗ W`. -/
def pureTensor (y : (Parity × V) × (Parity × W)) : V ⊗[R] W :=
  proj (𝕜 := R) y.1.1 y.1.2 ⊗ₜ[R] proj (𝕜 := R) y.2.1 y.2.2

/-- The homogeneous pure tensors span `V ⊗ W`. -/
private theorem span_pureTensor : Submodule.span R (Set.range (pureTensor (R := R) (V := V) (W := W))) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  induction x using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add]
    have h : ∀ p q, proj (𝕜 := R) p a ⊗ₜ[R] proj (𝕜 := R) q b ∈
        Submodule.span R (Set.range (pureTensor (R := R) (V := V) (W := W))) := fun p q =>
      Submodule.subset_span ⟨((p, a), (q, b)), rfl⟩
    exact add_mem (add_mem (h _ _) (h _ _)) (add_mem (h _ _) (h _ _))
  | add x y hx hy => exact add_mem hx hy

omit [Algebra ℚ R] in
/-- The multiples of a truncated family are truncated. -/
private theorem truncated_smul {P : Type*} [AddCommGroup P] [Module R P] {f : ℤ → ℤ → P} (hf : Truncated f) (r : R) :
    Truncated fun q p => r • f q p := by
  obtain ⟨⟨C, hC⟩, h⟩ := hf
  refine ⟨⟨C, fun i j hi => by rw [hC i j hi, smul_zero]⟩, fun D => ?_⟩
  obtain ⟨E, hE⟩ := h D
  exact ⟨E, fun i j hi hj => by rw [hE i j hi hj, smul_zero]⟩

omit [Algebra ℚ R] in
/-- Constants may be moved out of a product of two families. -/
private theorem conv_smul_smul {f : ℤ → ℤ → M} {g : ℤ → ℤ → N} (hf : Truncated f) (hg : Truncated g) (r s : R) :
    conv (TensorProduct.mk R M N) (fun q p => r • f q p) (fun q p => s • g q p) =
      fun q p => (r * s) • conv (TensorProduct.mk R M N) f g q p := by
  funext q p
  rw [conv, conv, smul_finsum' _ (conv_support _ hf hg q p)]
  exact finsum_congr fun x => by
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm]

/-- The Borcherds identity for homogeneous pure tensors, as a relation between three families of vectors. -/
private theorem tensorAct_borcherds {a c : V} {b d : W} {r p q s : Parity} (ha : proj (𝕜 := R) p a = a)
    (hb : proj (𝕜 := R) q b = b) (hc : proj (𝕜 := R) r c = c) (hd : proj (𝕜 := R) s d = d) (v : M ⊗[R] N) :
    Borcherds R (fun j i => tensorAct σ S' i (a ⊗ₜ b) (tensorAct σ S' j (c ⊗ₜ d) v))
      (fun i j => Parity.koszulSign R (p + q) (r + s) •
        tensorAct σ S' j (c ⊗ₜ d) (tensorAct σ S' i (a ⊗ₜ b) v))
      (fun k j => tensorAct σ S' j (prod (𝕜 := R) k (a ⊗ₜ[R] b) (c ⊗ₜ[R] d)) v) := by
  have h1 := truncated_act_act (tensorAct_truncation σ S')
  have h2 : ∀ (u w : V ⊗[R] W) (v : M ⊗[R] N), Truncated fun k j => tensorAct σ S' j (prod (𝕜 := R) k u w) v :=
    fun u w v => truncated_act_prod (tensorAct_truncation σ S') (VertexSuperAlgebra.truncation u w) v
  induction v using TensorProduct.inductionOn with
  | add v v' hv hv' =>
    simpa only [map_add, smul_add] using hv.add hv' (h1 _ _ _) (truncated_smul (h1 _ _ _) _) (h2 _ _ _) (h1 _ _ _)
      (truncated_smul (h1 _ _ _) _) (h2 _ _ _)
  | tmul x y =>
    set x' := Parity.koszulSign R r q • σ.pow (q + s) x with hx'
    have hF := truncated_act_act S.truncation
    have hF' := truncated_act_act S'.truncation
    have h := borcherds_conv (TensorProduct.mk R M N) (borcherds_family S ha hc x') (borcherds_family S' hb hd y)
      (hF _ _ _) (truncated_smul (hF _ _ _) _)
      (truncated_act_prod S.truncation (VertexSuperAlgebra.truncation (𝕜 := R) a c) x') (hF' _ _ _)
      (truncated_smul (hF' _ _ _) _) (truncated_act_prod S'.truncation (VertexSuperAlgebra.truncation (𝕜 := R) b d) y)
    rw [← tensorAct_tensorAct σ S' a hb hc hd x y, ← tensorAct_prod σ S' a hb hc hd x y,
      conv_smul_smul (hF _ _ _) (hF' _ _ _)] at h
    -- the signs of the second term
    have h3 : conv (TensorProduct.mk R M N) (fun i j => S.act j c (S.act i a x'))
        (fun i j => S'.act j d (S'.act i b y)) = fun i j => (Parity.koszulSign R r q * Parity.koszulSign R p s) •
          tensorAct σ S' j (c ⊗ₜ d) (tensorAct σ S' i (a ⊗ₜ b) (x ⊗ₜ y)) := by
      set x'' := Parity.koszulSign R p s • σ.pow (s + q) x with hx''
      have e : x' = (Parity.koszulSign R r q * Parity.koszulSign R p s) • x'' := by
        have e1 : q + s = s + q := by cases q <;> cases s <;> rfl
        rw [hx'', smul_smul, mul_assoc, Parity.koszulSign_mul_self, mul_one, hx', e1]
      have h4 := conv_smul_smul (hF c a x'') (hF' d b y) (Parity.koszulSign R r q * Parity.koszulSign R p s) 1
      simp only [one_smul, mul_one] at h4
      have h5 := tensorAct_tensorAct σ S' c hd ha hb x y
      rw [← hx''] at h5
      simp only [e, map_smul]
      rw [h4, ← h5]
    rw [h3] at h
    simp only [smul_smul] at h
    have e2 : Parity.koszulSign R p r * Parity.koszulSign R q s *
        (Parity.koszulSign R r q * Parity.koszulSign R p s) = Parity.koszulSign R (p + q) (r + s) := by
      rw [Parity.koszulSign_add_left, Parity.koszulSign_add_right, Parity.koszulSign_add_right,
        Parity.koszulSign_comm R r q]
      ring
    rwa [e2] at h

end VertexSuperModule.TensorAux

namespace VertexSuperModule

open TensorAux

section Tensor

variable {R V W M N : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {S : VertexSuperModule R V M} (σ : ModuleSign S) (S' : VertexSuperModule R W N)

/-- **The tensor product** of a module `S` over `V` and a module `S'` over `W`. The operator `σ` is a sign operator for
`S`. -/
def tensor : VertexSuperModule R (V ⊗[R] W) (M ⊗[R] N) :=
  ofSpan (g := pureTensor) (par := fun y => y.1.1 + y.2.1)
    (fun y => tensorProj_tmul_homog (proj_self (𝕜 := R) _ _) (proj_self (𝕜 := R) _ _)) (by exact span_pureTensor)
    (tensorAct σ S') (by exact fun y v => tensorAct_truncation σ S' _ v)
    (fun v => by
      induction v using TensorProduct.inductionOn with
      | tmul m x => exact (tensorAct_inl σ S' (-1) _ m x).trans (by rw [S.vac_neg_one])
      | add v w hv hw => rw [map_add, hv, hw])
    (fun n v hn => by
      induction v using TensorProduct.inductionOn with
      | tmul m x => exact (tensorAct_inl σ S' n _ m x).trans (by rw [S.vac_ne n m hn, TensorProduct.zero_tmul])
      | add v w hv hw => rw [map_add, hv, hw, add_zero])
    fun y y' v m n k => by
      have h := (borcherds_iff _ (truncated_act_act (tensorAct_truncation σ S') _ _ v)
        (truncated_smul (truncated_act_act (tensorAct_truncation σ S') _ _ v) _)).mp
          (tensorAct_borcherds σ S' (proj_self (𝕜 := R) y.1.1 y.1.2) (proj_self (𝕜 := R) y.2.1 y.2.2)
            (proj_self (𝕜 := R) y'.1.1 y'.1.2) (proj_self (𝕜 := R) y'.2.1 y'.2.2) v) m n k
      simp only [smul_smul] at h
      exact h

/-- **The action on pure tensors** with a homogeneous second factor, as a sum over all integers. Only finitely many
terms are not zero. -/
theorem tensor_act_tmul (n : ℤ) (a : V) {q : Parity} {b : W} (hb : proj (𝕜 := R) q b = b) (x : M) (y : N) :
    (tensor σ S').act n (a ⊗ₜ b) (x ⊗ₜ y) = ∑ᶠ i : ℤ, S.act i a (σ.pow q x) ⊗ₜ[R] S'.act (n - i - 1) b y :=
  tensorAct_tmul σ S' n a hb x y

/-- **The modes of `a ⊗ 1`** act on the first factor. -/
theorem tensor_act_inl (n : ℤ) (a : V) (x : M) (y : N) :
    (tensor σ S').act n (a ⊗ₜ vac (𝕜 := R)) (x ⊗ₜ y) = S.act n a x ⊗ₜ y := tensorAct_inl σ S' n a x y

/-- **The modes of `1 ⊗ b`** act on the second factor, with the sign operator on the first factor if `b` is odd. -/
theorem tensor_act_inr (n : ℤ) {q : Parity} {b : W} (hb : proj (𝕜 := R) q b = b) (x : M) (y : N) :
    (tensor σ S').act n (vac (𝕜 := R) ⊗ₜ b) (x ⊗ₜ y) = σ.pow q x ⊗ₜ S'.act n b y := tensorAct_inr σ S' n hb x y

/-- **Stable subspaces of a tensor product.** If the subspace `P ⊆ M` is stable under the modes of `V` and under the
sign operator, and if `Q ⊆ N` is stable under the modes of `W`, then `P ⊗ Q` is stable under the modes of `V ⊗ W`. -/
theorem tensor_act_mem {P : Submodule R M} {Q : Submodule R N} (hP : ∀ (n : ℤ) (a : V), ∀ x ∈ P, S.act n a x ∈ P)
    (hσ : ∀ x ∈ P, σ.sign x ∈ P) (hQ : ∀ (n : ℤ) (b : W), ∀ y ∈ Q, S'.act n b y ∈ Q) (n : ℤ) (u : V ⊗[R] W)
    {x : M ⊗[R] N} (hx : x ∈ tmulSpan P Q) : (tensor σ S').act n u x ∈ tmulSpan P Q := by
  have hσ' : ∀ (q : Parity), ∀ x ∈ P, σ.pow q x ∈ P := fun q x hx => by
    cases q
    · exact hx
    · exact hσ x hx
  have h : ∀ (a : V) (q : Parity) (b : W),
      (tensor σ S').act n (a ⊗ₜ proj (𝕜 := R) q b) x ∈ tmulSpan P Q := fun a q b => by
    refine (Submodule.span_le (p := (tmulSpan P Q).comap ((tensor σ S').act n (a ⊗ₜ proj (𝕜 := R) q b)))).mpr ?_ hx
    rintro _ ⟨y, hy, z, hz, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, tensor_act_tmul σ S' n a (proj_self (𝕜 := R) q b)]
    exact finsum_induction (· ∈ tmulSpan P Q) (zero_mem _) (fun _ _ => add_mem)
      fun i => tmul_mem_tmulSpan (hP i a _ (hσ' q y hy)) (hQ _ _ z hz)
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    rw [← proj_add (𝕜 := R) b, TensorProduct.tmul_add, map_add, LinearMap.add_apply]
    exact add_mem (h a .even b) (h a .odd b)
  | add u w hu hw => rw [map_add, LinearMap.add_apply]; exact add_mem hu hw

end Tensor

/-! ### Functoriality -/

section Map

variable {R V W M N V₁ W₁ M₁ N₁ : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V]
  [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] [AddCommGroup V₁] [Module R V₁] [VertexSuperAlgebra R V₁] [AddCommGroup W₁]
  [Module R W₁] [VertexSuperAlgebra R W₁] [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  {S : VertexSuperModule R V M} {σ : ModuleSign S} {S' : VertexSuperModule R W N} {S₁ : VertexSuperModule R V₁ M₁}
  {σ₁ : ModuleSign S₁} {S₁' : VertexSuperModule R W₁ N₁} {f : VertexAlgHom R V V₁} {h : VertexAlgHom R W W₁}
  {θ : M →ₗ[R] M₁} {κ : N →ₗ[R] N₁}

/-- **Functoriality of the tensor product of modules.** Let `θ` and `κ` be linear maps of modules that are compatible
with the actions along homomorphisms `f` and `h` of vertex superalgebras, and let `θ` commute with the sign operators.
Then `θ ⊗ κ` is compatible with the actions along `f ⊗ h`. -/
theorem tensor_act_map (hθ : ∀ (n : ℤ) a x, θ (S.act n a x) = S₁.act n (f a) (θ x))
    (hσ : ∀ x, θ (σ.sign x) = σ₁.sign (θ x)) (hκ : ∀ (n : ℤ) b y, κ (S'.act n b y) = S₁'.act n (h b) (κ y)) (n : ℤ)
    (u : V ⊗[R] W) (z : M ⊗[R] N) : TensorProduct.map θ κ ((tensor σ S').act n u z) =
      (tensor σ₁ S₁').act n (superTensorHom f h u) (TensorProduct.map θ κ z) := by
  have hσ' : ∀ (q : Parity) x, θ (σ.pow q x) = σ₁.pow q (θ x) := σ.map_pow σ₁ hσ
  -- pure tensors with a homogeneous second factor
  have key : ∀ (a : V) (q : Parity) (b : W) (x : M) (y : N),
      TensorProduct.map θ κ ((tensor σ S').act n (a ⊗ₜ proj (𝕜 := R) q b) (x ⊗ₜ y)) =
        (tensor σ₁ S₁').act n (f a ⊗ₜ h (proj (𝕜 := R) q b)) (θ x ⊗ₜ κ y) := fun a q b x y => by
    have hs : (fun i : ℤ => S.act i a (σ.pow q x) ⊗ₜ[R] S'.act (n - i - 1) (proj (𝕜 := R) q b) y).HasFiniteSupport :=
      convAct_support S.truncation S'.truncation n a _ (σ.pow q x ⊗ₜ y)
    rw [tensor_act_tmul σ S' n a (proj_self (𝕜 := R) q b), tensor_act_tmul σ₁ S₁' n (f a)
      (by rw [← h.map_proj, proj_self]), map_finsum _ hs]
    exact finsum_congr fun i => by rw [TensorProduct.map_tmul, hθ, hκ, hσ']
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul x y =>
    induction u using TensorProduct.inductionOn with
    | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
    | tmul a b =>
      rw [← proj_add (𝕜 := R) b]
      simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply, superTensorHom_tmul, TensorProduct.map_tmul, key]

end Map

/-! ### The adjoint modules -/

/-- **The tensor product of the adjoint modules** of two vertex superalgebras `V` and `W` is the adjoint module of
`V ⊗ W`: the elements of `V ⊗ W` act by their products. -/
theorem tensor_adjoint_act {K V W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V]
    [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W] (n : ℤ) (u z : V ⊗[K] W) :
    (tensor (ModuleSign.adjoint K V) (adjoint K W)).act n u z = prod (𝕜 := K) n u z := by
  -- pure tensors with homogeneous factors
  have key : ∀ (a : V) (q : Parity) (b : W) (r : Parity) (c : V) (d : W),
      (tensor (ModuleSign.adjoint K V) (adjoint K W)).act n (a ⊗ₜ proj (𝕜 := K) q b) (proj (𝕜 := K) r c ⊗ₜ d) =
        prod (𝕜 := K) n (a ⊗ₜ[K] proj (𝕜 := K) q b) (proj (𝕜 := K) r c ⊗ₜ[K] d) := fun a q b r c d => by
    have hs : (fun i : ℤ => prod (𝕜 := K) i a (proj (𝕜 := K) r c) ⊗ₜ[K]
        prod (𝕜 := K) (n - i - 1) (proj (𝕜 := K) q b) d).HasFiniteSupport :=
      convAct_support (VertexSuperAlgebra.truncation (𝕜 := K)) (VertexSuperAlgebra.truncation (𝕜 := K)) n a _
        (proj (𝕜 := K) r c ⊗ₜ d)
    rw [tensor_act_tmul _ _ n a (proj_self (𝕜 := K) q b), prod_tmul_finsum n a (proj_self (𝕜 := K) q b)
      (proj_self (𝕜 := K) r c) d, ModuleSign.adjoint_pow, signTwist_of_homog q (proj_self (𝕜 := K) r c),
      smul_finsum' _ hs]
    exact finsum_congr fun i => by rw [map_smul, TensorProduct.smul_tmul']; rfl
  induction u using TensorProduct.inductionOn with
  | add u w hu hw => simp only [map_add, LinearMap.add_apply, hu, hw]
  | tmul a b =>
    induction z using TensorProduct.inductionOn with
    | add z w hz hw => simp only [map_add, hz, hw]
    | tmul c d =>
      rw [← proj_add (𝕜 := K) b, ← proj_add (𝕜 := K) c]
      simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, LinearMap.add_apply, key]

end VertexSuperModule

/-! ### The sign operator of a tensor product -/

section Sign

variable {K V W : Type*} [Field K] [Algebra ℚ K] [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]
  [AddCommGroup W] [Module K W] [VertexSuperAlgebra K W]

/-- **A sign operator intertwines the modes with the modes of the parity twist**: `σ(a₍ₙ₎x) = (σa)₍ₙ₎σ(x)`, where
`σa = (-1)^{|a|} a`. -/
theorem ModuleSign.sign_act_signTwist {M : Type*} [AddCommGroup M] [Module K M]
    {S : VertexSuperModule K V M} (σ : ModuleSign S) (n : ℤ) (a : V) (x : M) :
    σ.sign (S.act n a x) = S.act n (signTwist (𝕜 := K) Parity.odd a) (σ.sign x) := by
  have h := fun q => σ.sign_act n (proj_self (𝕜 := K) q a) x
  conv_lhs => rw [← proj_add (𝕜 := K) a]
  rw [map_add, LinearMap.add_apply, map_add, h, h, signTwist, LinearMap.add_apply, LinearMap.smul_apply, map_add,
    map_smul, LinearMap.add_apply, LinearMap.smul_apply, Parity.koszulSign_even_left, one_smul,
    Parity.koszulSign_comm]

/-- The tensor product of the parity twists of `V` and `W` is the parity twist of `V ⊗ W`. -/
theorem superTensorHom_signTwist (u : V ⊗[K] W) :
    superTensorHom (signTwistHom K V Parity.odd) (signTwistHom K W Parity.odd) u =
      signTwist (𝕜 := K) Parity.odd u := by
  induction u using TensorProduct.inductionOn with
  | tmul a b =>
    -- on homogeneous pure tensors both sides are `(-1)^{|a| + |b|} a ⊗ b`
    have key : ∀ q r, superTensorHom (signTwistHom K V Parity.odd) (signTwistHom K W Parity.odd)
        (proj (𝕜 := K) q a ⊗ₜ proj (𝕜 := K) r b) =
          signTwist (𝕜 := K) Parity.odd (proj (𝕜 := K) q a ⊗ₜ[K] proj (𝕜 := K) r b) := fun q r => by
      rw [superTensorHom_tmul, signTwistHom_apply, signTwistHom_apply, signTwist_of_homog _ (proj_self q a),
        signTwist_of_homog _ (proj_self r b),
        signTwist_of_homog (p := q + r) _ (tensorProj_tmul_homog (proj_self q a) (proj_self r b)),
        TensorProduct.smul_tmul_smul, Parity.koszulSign_add_right]
    rw [← proj_add (𝕜 := K) a, ← proj_add (𝕜 := K) b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, key]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- **The sign operator of a tensor product of modules**: `σ ⊗ σ'`. -/
def ModuleSign.tensor {M N : Type*} [AddCommGroup M] [Module K M] [AddCommGroup N]
    [Module K N] {S : VertexSuperModule K V M} {S' : VertexSuperModule K W N} (σ : ModuleSign S)
    (σ' : ModuleSign S') : ModuleSign (VertexSuperModule.tensor σ S') where
  sign := TensorProduct.map σ.sign σ'.sign
  sign_sign x := by
    induction x using TensorProduct.inductionOn with
    | tmul a b => rw [TensorProduct.map_tmul, TensorProduct.map_tmul, σ.sign_sign, σ'.sign_sign]
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  sign_act n p a ha x := by
    -- `σ ⊗ σ'` intertwines the modes of `a` with those of the parity twist of `a`
    have h := VertexSuperModule.tensor_act_map (σ₁ := σ) (S₁' := S') (f := signTwistHom K V Parity.odd)
      (h := signTwistHom K W Parity.odd) (θ := σ.sign) (κ := σ'.sign) (fun n a x => σ.sign_act_signTwist n a x)
      (fun _ => rfl) (fun n b y => σ'.sign_act_signTwist n b y) n a x
    rw [superTensorHom_signTwist, signTwist_of_homog _ ha, map_smul, LinearMap.smul_apply,
      Parity.koszulSign_comm] at h
    exact h

end Sign

/-! ### Homomorphisms of modules over a tensor product -/

section Homomorphisms

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]

/-- **A map that intertwines the modes of two homogeneous vectors intertwines the modes of their products.** -/
theorem VertexSuperModule.map_act_prod_of_homog {U M M' : Type*} [AddCommGroup U] [Module R U]
    [VertexSuperAlgebra R U] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
    {S : VertexSuperModule R U M} {S' : VertexSuperModule R U M'} {θ : M →ₗ[R] M'} {p q : Parity} {a b : U}
    (ha : proj (𝕜 := R) p a = a) (hb : proj (𝕜 := R) q b = b) (hA : ∀ (n : ℤ) v, θ (S.act n a v) = S'.act n a (θ v))
    (hB : ∀ (n : ℤ) v, θ (S.act n b v) = S'.act n b (θ v)) (k n : ℤ) (v : M) :
    θ (S.act n (prod (𝕜 := R) k a b) v) = S'.act n (prod (𝕜 := R) k a b) (θ v) := by
  obtain ⟨N₁, h₁⟩ := S.truncation_nat b v n
  obtain ⟨N₂, h₂⟩ := S.truncation a v
  -- both sides by the iterate formula, with the same coefficients
  rw [S.iterate_formula ha hb, S'.iterate_formula ha hb, map_finiteSum θ ⟨N₁ + N₂, fun j hj => ?_⟩]
  · refine finiteSum_congr fun j => ?_
    rw [map_smul, map_sub, map_smul, hA, hB, hB, hA]
  · rw [h₁ j (by omega), h₂ j (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]

/-- **A map between two modules over `V ⊗ W` that intertwines the modes of the vectors `a ⊗ 1` and `1 ⊗ b`
intertwines all modes**, since `a ⊗ b = (a ⊗ 1)₍₋₁₎(1 ⊗ b)`. -/
theorem VertexSuperModule.map_act_of_inl_inr {P P' : Type*} [AddCommGroup P] [Module R P] [AddCommGroup P']
    [Module R P']
    {T : VertexSuperModule R (V ⊗[R] W) P} {T' : VertexSuperModule R (V ⊗[R] W) P'} {θ : P →ₗ[R] P'}
    (hA : ∀ (a : V) (n : ℤ) z, θ (T.act n (a ⊗ₜ vac (𝕜 := R)) z) = T'.act n (a ⊗ₜ vac (𝕜 := R)) (θ z))
    (hB : ∀ (q : Parity) (b : W), proj (𝕜 := R) q b = b → ∀ (n : ℤ) z,
      θ (T.act n (vac (𝕜 := R) ⊗ₜ b) z) = T'.act n (vac (𝕜 := R) ⊗ₜ b) (θ z))
    (u : V ⊗[R] W) (n : ℤ) (z : P) : θ (T.act n u z) = T'.act n u (θ z) := by
  have hadd : ∀ u u' : V ⊗[R] W, (∀ (n : ℤ) z, θ (T.act n u z) = T'.act n u (θ z)) →
      (∀ (n : ℤ) z, θ (T.act n u' z) = T'.act n u' (θ z)) → ∀ (n : ℤ) z,
        θ (T.act n (u + u') z) = T'.act n (u + u') (θ z) := fun u u' hu hu' n z => by
    rw [map_add, LinearMap.add_apply, map_add, hu, hu', map_add, LinearMap.add_apply]
  have hpure : ∀ (p q : Parity) (a : V) (b : W), proj (𝕜 := R) p a = a → proj (𝕜 := R) q b = b →
      ∀ (n : ℤ) z, θ (T.act n (a ⊗ₜ b) z) = T'.act n (a ⊗ₜ b) (θ z) := fun p q a b ha hb n z => by
    have ha' : proj (𝕜 := R) p (a ⊗ₜ[R] vac (𝕜 := R) : V ⊗[R] W) = a ⊗ₜ vac (𝕜 := R) :=
      ((VertexAlgebraTools.tensorInlHom (𝕜 := R) (W := W)).map_proj p a).symm.trans (congrArg _ ha)
    have hb' : proj (𝕜 := R) q (vac (𝕜 := R) ⊗ₜ[R] b : V ⊗[R] W) = vac (𝕜 := R) ⊗ₜ b :=
      ((VertexAlgebraTools.tensorInrHom (𝕜 := R) (V := V)).map_proj q b).symm.trans (congrArg _ hb)
    have e1 : (a ⊗ₜ[R] b : V ⊗[R] W) = prod (𝕜 := R) (-1) (a ⊗ₜ vac (𝕜 := R)) (vac (𝕜 := R) ⊗ₜ b) := by
      rw [VertexAlgebraTools.tensor_prod_vac_right_tmul, prod_vac_neg_one]
    rw [e1]
    exact VertexSuperModule.map_act_prod_of_homog ha' hb' (hA a) (hB q b hb) (-1) n z
  induction u using TensorProduct.inductionOn generalizing n z with
  | tmul a b =>
    rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b, TensorProduct.add_tmul, TensorProduct.tmul_add,
      TensorProduct.tmul_add]
    exact hadd _ _ (hadd _ _ (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))
      (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))) (hadd _ _ (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))
        (hpure _ _ _ _ (proj_self _ _) (proj_self _ _))) n z
  | add u u' hu hu' => exact hadd u u' (fun n z => hu n z) (fun n z => hu' n z) n z

variable {M N C₁ C₂ : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup C₁]
  [Module R C₁] [VertexAlgebra R C₁] [AddCommGroup C₂] [Module R C₂] [VertexAlgebra R C₂] {S : VertexSuperModule R V M}
  (σ : ModuleSign S) (S' : VertexSuperModule R W N)

/-- **Even vertex algebras on a tensor product of modules.** Let `f₁ : C₁ → V` and `f₂ : C₂ → W` be homomorphisms from
even vertex algebras. Then `C₁ ⊗ C₂` acts on `M ⊗ N` through `f₁ ⊗ f₂` as on the tensor product of the module `M` over
`C₁` and the module `N` over `C₂`; the sign operator does not enter. -/
theorem VertexSuperModule.tensor_act_superTensorHom (f₁ : VertexAlgHom R C₁ V) (f₂ : VertexAlgHom R C₂ W) (n : ℤ)
    (x : C₁ ⊗[R] C₂)
    (t : M ⊗[R] N) :
    letI := (S.comap f₁).toVertexModule
    letI := (S'.comap f₂).toVertexModule
    (VertexSuperModule.tensor σ S').act n (superTensorHom f₁ f₂ x) t =
      (VertexModule.tensor : VertexModule R (C₁ ⊗[R] C₂) (M ⊗[R] N)).act n x t := by
  let := (S.comap f₁).toVertexModule
  let := (S'.comap f₂).toVertexModule
  -- the identity is a homomorphism between two structures of a module over `C₁ ⊗ C₂`
  refine @VertexModule.isHom_of_tmul_vac R C₁ C₂ _ _ _ _ _ _ _ _ (M ⊗[R] N) (M ⊗[R] N) _ _
    ((VertexSuperModule.tensor σ S').comap (superTensorHom f₁ f₂)).toVertexModule _ _ VertexModule.tensor
    LinearMap.id (fun n a u => ?_) (fun n b u => ?_) n x t
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_left n a v w).symm
      change (VertexSuperModule.tensor σ S').act n (f₁ a ⊗ₜ[R] f₂ (vac (𝕜 := R))) (v ⊗ₜ[R] w) = _
      rw [f₂.map_vac]
      exact VertexSuperModule.tensor_act_inl σ S' n (f₁ a) v w
  · induction u using TensorProduct.inductionOn with
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul v w =>
      refine Eq.trans ?_ (VertexModule.tensor_act_right n b v w).symm
      change (VertexSuperModule.tensor σ S').act n (f₁ (vac (𝕜 := R)) ⊗ₜ[R] f₂ b) (v ⊗ₜ[R] w) = _
      rw [f₁.map_vac]
      exact VertexSuperModule.tensor_act_inr σ S' n (q := Parity.even)
        (by rw [← VertexAlgHom.map_proj, VertexAlgebra.proj_even_eq]) v w

end Homomorphisms

end VertexAlgebraTools

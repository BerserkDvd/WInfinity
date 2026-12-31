module

public import VertexAlgebraTools.Constructions.TensorProducts
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.Flat.Basic

import VertexAlgebraTools.Algebra.Eigenvectors
import Mathlib.Tactic.Abel

/-!
# Tensor products of vertex algebras: maps, leading terms and detection

Tools for coproducts, that is, for homomorphisms `Δ : U → V ⊗ W`.

* `prod_neg_one_primitive`: the normally ordered product of two vectors of the form `p ⊗ 1 + 1 ⊗ r`. If there are odd
  vectors, it contains a sign (`prod_neg_one_primitive_of_homogeneous`).
* `map_tensorAssoc`: the associativity isomorphism commutes with semilinear maps of the factors, also for vertex
  superalgebras. `map_superTensorComm`: the exchange of the factors commutes with semilinear maps of the factors that
  preserve the parity.
* `map_word_sub_mem`: **leading terms.** Let `V` and `W` be algebras without odd vectors. Let the vectors `gᵢ` have
  positive degrees, and let their singular products `gᵢ₍ₙ₎gⱼ`, `n ≥ 0`, be combinations of words of a degree less than
  the sum of the two degrees (`PoleBound`). If `Δ(hᵢ) - gᵢ ⊗ 1` is a combination of vectors `x ⊗ y`, where `x` has a
  smaller degree than `gᵢ`, then the same is true for words in the `hᵢ` and the `gᵢ`.
* `injective_of_leading`: so `Δ` is injective, if the ordered words in the `hᵢ` span `U`, the ordered words in the `gᵢ`
  are linearly independent, and a linear functional on `W` has the value one on the vacuum.
* `EventuallyIndependent`: **detection.** Let `P` be a ring of parameters. A family of semilinear maps `φⱼ` from a free
  `P`-module, for example the specializations at infinitely many values of the parameters, detects the vectors if it
  maps every finite set of basis vectors to linearly independent vectors for almost all `j`. Tensor products of such
  families detect the vectors of the tensor product, if one of the two target modules is flat
  (`EventuallyIndependent.tensor`). Two vectors with the same images for almost all `j` are equal, if an element of `P`
  is zero as soon as it vanishes at almost all `j` (`EventuallyIndependent.eq`). So an identity in a tensor product can
  be proved at special values of the parameters.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra
open scoped TensorProduct

/-! ### Maps and products -/

section Maps

variable {R S V V' W W' : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S}
  [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module R W] [VertexSuperAlgebra R W]
  [AddCommGroup V'] [Module S V'] [VertexSuperAlgebra S V'] [AddCommGroup W'] [Module S W'] [VertexSuperAlgebra S W']

/-- **The normally ordered product of two vectors of the form `p ⊗ 1 + 1 ⊗ r`** in a tensor product of vertex
superalgebras, if `q` and `r` are even or odd:
`(p ⊗ 1 + 1 ⊗ r)₍₋₁₎(q ⊗ 1 + 1 ⊗ s) = p₍₋₁₎q ⊗ 1 + 1 ⊗ r₍₋₁₎s + p ⊗ s + (-1)^{|q||r|} q ⊗ r`. -/
theorem prod_neg_one_primitive_of_homogeneous {a b : Parity} (p : V) {q : V} {r : W} (s : W)
    (hq : proj (𝕜 := R) a q = q) (hr : proj (𝕜 := R) b r = r) :
    prod (𝕜 := R) (-1) (p ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] r) (q ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] s) =
      prod (𝕜 := R) (-1) p q ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ prod (𝕜 := R) (-1) r s +
        (p ⊗ₜ[R] s + Parity.koszulSign R b a • (q ⊗ₜ[R] r)) := by
  simp only [map_add, LinearMap.add_apply, prod_tmul_vac_left, prod_right_vac,
    prod_right_of_homogeneous (-1) (vac (𝕜 := R)) hq hr, prod_neg_one_vac]
  abel

/-- The normally ordered product of two vectors of the form `p ⊗ 1 + 1 ⊗ r`, for algebras without odd vectors. -/
theorem prod_neg_one_primitive [AllEven R V] [AllEven R W] (p q : V) (r s : W) :
    prod (𝕜 := R) (-1) (p ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] r) (q ⊗ₜ[R] vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ[R] s) =
      prod (𝕜 := R) (-1) p q ⊗ₜ vac (𝕜 := R) + vac (𝕜 := R) ⊗ₜ prod (𝕜 := R) (-1) r s +
        (p ⊗ₜ[R] s + q ⊗ₜ[R] r) := by
  rw [prod_neg_one_primitive_of_homogeneous p s (AllEven.proj_even_eq (R := R) q) (AllEven.proj_even_eq (R := R) r),
    Parity.koszulSign_even_left, one_smul]

/-- The associativity isomorphism of the tensor product commutes with semilinear maps of the three factors. -/
theorem map_tensorAssoc {U U' : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U] [AddCommGroup U']
    [Module S U'] [VertexSuperAlgebra S U'] (f : V →ₛₗ[σ] V') (g : W →ₛₗ[σ] W') (h : U →ₛₗ[σ] U')
    (t : (V ⊗[R] W) ⊗[R] U) : TensorProduct.map f (TensorProduct.map g h) (tensorAssoc R V W U t) =
      tensorAssoc S V' W' U' (TensorProduct.map (TensorProduct.map f g) h t) := by
  induction t using TensorProduct.inductionOn with
  | tmul x z =>
    induction x using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- The exchange of the factors maps `a ⊗ 1` to `1 ⊗ a`, also if the vector `a` is neither even nor odd. -/
theorem superTensorComm_tmul_vac (a : V) :
    superTensorComm R V W (a ⊗ₜ vac (𝕜 := R)) = vac (𝕜 := R) ⊗ₜ a := by
  have h (p : Parity) : superTensorComm R V W (proj (𝕜 := R) p a ⊗ₜ vac (𝕜 := R)) =
      vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) p a := by
    rw [superTensorComm_tmul (proj_self p a) proj_vac, Parity.koszulSign_even_right, one_smul]
  rw [← proj_add (𝕜 := R) a]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h]

/-- The exchange of the factors maps `1 ⊗ b` to `b ⊗ 1`, also if the vector `b` is neither even nor odd. -/
theorem superTensorComm_vac_tmul (b : W) :
    superTensorComm R V W (vac (𝕜 := R) ⊗ₜ b) = b ⊗ₜ vac (𝕜 := R) := by
  have h (p : Parity) : superTensorComm R V W (vac (𝕜 := R) ⊗ₜ proj (𝕜 := R) p b) =
      proj (𝕜 := R) p b ⊗ₜ vac (𝕜 := R) := by
    rw [superTensorComm_tmul proj_vac (proj_self p b), Parity.koszulSign_even_left, one_smul]
  rw [← proj_add (𝕜 := R) b]
  simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, h]

/-- The exchange of the factors of a tensor product commutes with semilinear maps of the two factors that preserve the
parity. -/
theorem map_superTensorComm {f : V →ₛₗ[σ] V'} {g : W →ₛₗ[σ] W'}
    (hf : ∀ (q : Parity) (a : V), f (proj (𝕜 := R) q a) = proj (𝕜 := S) q (f a))
    (hg : ∀ (q : Parity) (b : W), g (proj (𝕜 := R) q b) = proj (𝕜 := S) q (g b)) (t : V ⊗[R] W) :
    TensorProduct.map g f (superTensorComm R V W t) = superTensorComm S V' W' (TensorProduct.map f g t) := by
  induction t using TensorProduct.inductionOn with
  | tmul a b =>
    have h (p q : Parity) : TensorProduct.map g f (superTensorComm R V W (proj (𝕜 := R) p a ⊗ₜ proj (𝕜 := R) q b)) =
        superTensorComm S V' W' (f (proj (𝕜 := R) p a) ⊗ₜ g (proj (𝕜 := R) q b)) := by
      rw [superTensorComm_tmul (proj_self p a) (proj_self q b), map_smulₛₗ, LinearOPE.map_koszulSign,
        TensorProduct.map_tmul, superTensorComm_tmul (by rw [← hf, proj_self]) (by rw [← hg, proj_self])]
    rw [← proj_add (𝕜 := R) a, ← proj_add (𝕜 := R) b]
    simp only [TensorProduct.add_tmul, TensorProduct.tmul_add, map_add, TensorProduct.map_tmul, h]
  | add x y hx hy => simp only [map_add, hx, hy]

end Maps

/-! ### Leading terms in a tensor product -/

section LeadingTerm

variable {R V W ι : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V]
  [AddCommGroup W] [Module R W] {g : ι → V} {deg : ι → ℕ}

variable (W) in
/-- The span of the vectors `x ⊗ y`, where `x` is a word of degree less than `d` in the vectors `g i`. -/
def lowTensor (g : ι → V) (deg : ι → ℕ) (d : ℕ) : Submodule R (V ⊗[R] W) :=
  Submodule.span R {z | ∃ (l : List (ι × ℕ)) (y : W), listDeg deg l < d ∧ z = modeWord R g l ⊗ₜ[R] y}

/-- The spaces `lowTensor` increase with the degree. -/
theorem lowTensor_mono {d e : ℕ} (h : d ≤ e) : lowTensor W g deg d ≤ lowTensor (R := R) W g deg e :=
  Submodule.span_mono fun _ ⟨l, y, hl, hz⟩ => ⟨l, y, hl.trans_le h, hz⟩

/-- A vector `x ⊗ y` belongs to `lowTensor`, if `x` has a smaller degree. -/
theorem tmul_mem_lowTensor {d k : ℕ} (h : k < d) {x : V} (hx : x ∈ wordSpan R g deg k) (y : W) :
    x ⊗ₜ[R] y ∈ lowTensor W g deg d := by
  induction hx using Submodule.span_induction with
  | mem x hx => obtain ⟨l, hl, rfl⟩ := hx; exact Submodule.subset_span ⟨l, y, hl.trans_lt h, rfl⟩
  | zero => rw [TensorProduct.zero_tmul]; exact zero_mem _
  | add x x' _ _ hx hx' => rw [TensorProduct.add_tmul]; exact add_mem hx hx'
  | smul r x _ hx => rw [← TensorProduct.smul_tmul']; exact Submodule.smul_mem _ r hx

variable [VertexAlgebra R W]

/-- Let the singular products of the `g i` have a lower degree (`PoleBound`). Then the degree of a product is at most
the sum of the degrees. -/
theorem prod_mem_lowTensor (hb : PoleBound R g deg) {d e k : ℕ} (h : d + e ≤ k + 1) {z z' : V ⊗[R] W}
    (hz : z ∈ lowTensor W g deg d) (hz' : z' ∈ lowTensor W g deg e) (n : ℤ) :
    prod (𝕜 := R) n z z' ∈ lowTensor W g deg k := by
  induction hz, hz' using Submodule.span_induction₂ with
  | mem_mem z z' hz hz' =>
    obtain ⟨l, y, hl, rfl⟩ := hz
    obtain ⟨l', y', hl', rfl⟩ := hz'
    obtain ⟨A, B, hA, hB⟩ := exists_prod_tmul_bounds (R := R) n (modeWord R g l) (modeWord R g l') y y'
    rw [prod_tmul n _ _ _ _ hA hB]
    exact sum_mem fun r _ =>
      tmul_mem_lowTensor (by omega) (hb.prod_mem (modeWord_mem le_rfl) (modeWord_mem le_rfl) r) _
  | zero_left z' _ => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
  | zero_right z _ => rw [map_zero]; exact zero_mem _
  | add_left z₁ z₂ z' _ _ _ h₁ h₂ => rw [map_add, LinearMap.add_apply]; exact add_mem h₁ h₂
  | add_right z z₁ z₂ _ _ _ h₁ h₂ => rw [map_add]; exact add_mem h₁ h₂
  | smul_left r z z' _ _ h => rw [map_smul, LinearMap.smul_apply]; exact Submodule.smul_mem _ r h
  | smul_right r z z' _ _ h => rw [map_smul]; exact Submodule.smul_mem _ r h

/-- **Leading terms.** Let the `g i` have positive degrees, and let their singular products be combinations of words of
a degree less than the sum of the two degrees (`PoleBound`). Let `φ` be a homomorphism to a tensor product, such that
`φ (h i) - g i ⊗ 1` is a combination of vectors `x ⊗ y`, where `x` has a degree less than the degree of `g i`. Then the
same is true for words. -/
theorem map_word_sub_mem {U : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] {h : ι → U}
    {φ : U →ₗ[R] V ⊗[R] W} (hb : PoleBound R g deg) (hφ : IsVertexHom φ)
    (hg : ∀ i, φ (h i) - g i ⊗ₜ vac (𝕜 := R) ∈ lowTensor W g deg (deg i)) (l : List (ι × ℕ)) :
    φ (modeWord R h l) - modeWord R g l ⊗ₜ vac (𝕜 := R) ∈ lowTensor W g deg (listDeg deg l) := by
  induction l with
  | nil => rw [modeWord_nil, modeWord_nil, hφ.map_vac, vac_tensor, sub_self]; exact zero_mem _
  | cons p l ih =>
    have h1 := tmul_mem_lowTensor (Nat.lt_succ_self _) (gen_mem_wordSpan (R := R) (g := g) (deg := deg) p.1 le_rfl)
      (vac (𝕜 := R) (V := W))
    have h2 := add_mem (lowTensor_mono (Nat.le_succ _) ih) (tmul_mem_lowTensor (Nat.lt_succ_self _)
      (modeWord_mem (R := R) (g := g) (deg := deg) (l := l) le_rfl) (vac (𝕜 := R) (V := W)))
    rw [sub_add_cancel] at h2
    -- `φ(h)₍ₙ₎φ(w') - (g ⊗ 1)₍ₙ₎(w ⊗ 1) = (φ(h) - g ⊗ 1)₍ₙ₎φ(w') + (g ⊗ 1)₍ₙ₎(φ(w') - w ⊗ 1)`
    have hk : listDeg deg (p :: l) = deg p.1 + listDeg deg l := listDeg_cons _ _ _
    have h3 := add_mem (prod_mem_lowTensor (k := listDeg deg (p :: l)) hb (by omega) (hg p.1) h2 (-1 - (p.2 : ℤ)))
      (prod_mem_lowTensor (k := listDeg deg (p :: l)) hb (by omega) h1 ih (-1 - (p.2 : ℤ)))
    rwa [map_sub, LinearMap.sub_apply, map_sub, sub_add_sub_cancel, prod_tmul_vac_left, ← hφ.map_prod] at h3

/-- **A criterion for the injectivity of a coproduct.** Let the `g i` satisfy the condition `PoleBound`, let the ordered
words in them be linearly independent, and let the ordered words in the vectors `h i` span `U`. Let
`φ (h i) - g i ⊗ 1` be a combination of vectors `x ⊗ y`, where `x` has a degree less than the degree of `g i`. If there
is a linear functional on `W` that is one on the vacuum, then `φ` is injective. -/
theorem injective_of_leading {U : Type*} [AddCommGroup U] [Module R U] [VertexAlgebra R U] {h : ι → U}
    {φ : U →ₗ[R] V ⊗[R] W} (hb : PoleBound R g deg)
    (hφ : IsVertexHom φ) (hg : ∀ i, φ (h i) - g i ⊗ₜ vac (𝕜 := R) ∈ lowTensor W g deg (deg i))
    (ord : Multiset (ι × ℕ) → List (ι × ℕ)) (hord : ∀ m, (ord m : Multiset _) = m)
    (hU : Submodule.span R (Set.range fun m => modeWord R h (ord m)) = ⊤)
    (hV : LinearIndependent R fun m => modeWord R g (ord m)) {χ : W →ₗ[R] R} (hχ : χ (vac (𝕜 := R)) = 1) :
    Function.Injective φ := by
  let ψ : V ⊗[R] W →ₗ[R] V := (TensorProduct.rid R V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id χ
  have hψ : ∀ x y, ψ (x ⊗ₜ y) = χ y • x := fun x y => TensorProduct.rid_tmul _ _
  have hperm : ∀ l : List (ι × ℕ), (ord (l : Multiset _)).Perm l := fun l => Multiset.coe_eq_coe.mp (hord _)
  -- the vectors of `lowTensor` are mapped to combinations of ordered words of smaller degree
  have hlow : ∀ d, ∀ z ∈ lowTensor W g deg d, ψ z ∈
      Submodule.span R ((fun m => modeWord R g (ord m)) '' {m | listDeg deg (ord m) < d}) := fun d z hz => by
    refine (Submodule.span_le (p := (Submodule.span R ((fun m => modeWord R g (ord m)) ''
      {m | listDeg deg (ord m) < d})).comap ψ)).mpr ?_ hz
    rintro _ ⟨l, y, hl, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, hψ]
    refine Submodule.smul_mem _ _ (Submodule.span_mono ?_
      (hb.wordSpan_le_sorted (fun l => ord l) hperm _ (modeWord_mem (R := R) (g := g) (l := l) le_rfl)))
    rintro _ ⟨l', hl', rfl⟩
    exact ⟨l', by rw [Set.mem_ofPred_eq, listDeg_perm deg (hperm l')]; exact hl'.trans_lt hl, rfl⟩
  have h1 : LinearIndependent R fun m => (ψ ∘ₗ φ) (modeWord R h (ord m)) :=
    linearIndependent_of_sub_mem (fun m => listDeg deg (ord m)) hV fun m => by
      have h2 := hlow _ _ (map_word_sub_mem hb hφ hg (ord m))
      rwa [map_sub, hψ, hχ, one_smul] at h2
  have h3 := LinearMap.injective_of_linearIndependent (f := ψ ∘ₗ φ) hU h1
  exact Function.Injective.of_comp (f := ψ) h3

end LeadingTerm

/-! ### Vectors of free modules and their images at the points of the base ring -/

section Detection

open Filter

variable {P S J ι κ M N M' N' : Type*} [CommRing P] [CommRing S] {l : Filter J} {σ : J → P →+* S}
  [AddCommGroup M] [Module P M] [AddCommGroup N] [Module S N] [AddCommGroup M'] [Module P M'] [AddCommGroup N']
  [Module S N']

/-- Let `σ j : P → S` be ring homomorphisms and let the maps `φ j` from a free `P`-module with the basis `b` to an
`S`-module be semilinear over the `σ j`. **The maps detect the vectors** if for every finite set of basis vectors the
images under `φ j` are linearly independent for almost all `j`, in the sense of the filter `l`. -/
def EventuallyIndependent (l : Filter J) (b : Module.Basis ι P M) (φ : ∀ j, M →ₛₗ[σ j] N) : Prop :=
  ∀ t : Finset ι, ∀ᶠ j in l, LinearIndepOn S (fun i => φ j (b i)) (t : Set ι)

/-- Let the target `N` of the maps `φ j` be a flat module. If the maps `φ j` and the maps `φ' j` detect the vectors of
two free modules, then their tensor products detect the vectors of the tensor product. -/
theorem EventuallyIndependent.tensor [Module.Flat S N] {b : Module.Basis ι P M} {φ : ∀ j, M →ₛₗ[σ j] N}
    (h : EventuallyIndependent l b φ) {b' : Module.Basis κ P M'} {φ' : ∀ j, M' →ₛₗ[σ j] N'}
    (h' : EventuallyIndependent l b' φ') :
    EventuallyIndependent l (b.tensorProduct b') fun j => TensorProduct.map (φ j) (φ' j) := fun t => by
  classical
  filter_upwards [h (t.image Prod.fst), h' (t.image Prod.snd)] with j hj hj'
  simp only [Module.Basis.tensorProduct_apply', TensorProduct.map_tmul]
  exact (TensorProduct.LinearIndepOn.tmul_of_flat_left hj hj').mono fun i hi =>
    ⟨Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi), Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi)⟩

/-- Let an element of `P` be zero if its images under almost all `σ j` vanish. If the maps `φ j` detect the vectors, two
vectors with the same images under almost all `φ j` are equal. -/
theorem EventuallyIndependent.eq {b : Module.Basis ι P M} {φ : ∀ j, M →ₛₗ[σ j] N} (h : EventuallyIndependent l b φ)
    (hσ : ∀ p, (∀ᶠ j in l, σ j p = 0) → p = 0) {x y : M} (hxy : ∀ᶠ j in l, φ j x = φ j y) : x = y := by
  suffices ∀ z, (∀ᶠ j in l, φ j z = 0) → z = 0 from
    sub_eq_zero.mp (this _ (hxy.mono fun j hj => by rw [map_sub, hj, sub_self]))
  refine fun z hz => b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i => ?_)
  by_cases hi : i ∈ (b.repr z).support
  · refine hσ _ (((h (b.repr z).support).and hz).mono fun j hj =>
      linearIndepOn_finset_iff.mp hj.1 (fun i => σ j (b.repr z i)) ?_ i hi)
    have h1 := congrArg (φ j) (b.linearCombination_repr z)
    rw [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, hj.2] at h1
    simpa only [map_smulₛₗ] using h1
  · exact Finsupp.notMem_support_iff.mp hi

end Detection

end VertexAlgebraTools

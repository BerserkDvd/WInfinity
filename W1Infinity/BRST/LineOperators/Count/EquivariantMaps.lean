module

public import Mathlib.RingTheory.Artinian.Module
public import W1Infinity.BRST.LineOperators.Count.LineBlocks
public import W1Infinity.BRST.LineOperators.LeadingTerms.ModeEnergy

import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Spaces of equivariant maps to representations with letters

Let `F` be the free supercommutative algebra of the letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree`), let `τ` and
`σ` be representations of `𝔤𝔩(M|L)`, and let the basis vector `j` of `τ` have the weight `k j`. This file contains the
spaces of the equivariant maps from `σ` to `τ ⊗ F` for a restricted set of letters, and the linear maps that are used to
compare the dimensions of such spaces.

* `weightMaps O E P σ w`: the linear maps `f` from `σ` to a space `T` with operators `O_x` for the matrix units, such
  that `f(E_x u) = O_x f(u)`, such that all values belong to the subspace `P`, and such that they are eigenvectors of
  the operator `E` with the eigenvalue `w`. For `P = T` this is another description of the families of vectors
  `weightFamilies O E σ w` of `LineFree`: the family `Φ` corresponds to the map `u ↦ ∑_j u_j Φ_j`
  (`mem_weightFamilies_iff`).
* `lineMaps n τ k σ w D E`: **the equivariant maps of the weight `w` from `σ` to `τ ⊗ F`** that contain only the letters
  `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E`. The dimension is finite (`finite_lineMaps`). For
  `D = E = 0` these are equivariant maps from `σ` to `τ` (`exists_lineMaps_zero_injective`).
* `finrank_lineInv_le_lineMaps`: **the letters that occur for a given weight.** Let the weights `k j` be at least zero.
  For `D ≥ w` and `n + E > w` every equivariant map of the weight `w` contains only letters with `i ≤ D` and `i ≤ E`,
  respectively. So `dim lineInv n τ k σ w ≤ dim lineMaps n τ k σ w D E`.
* `stepMap C`: a linear map `C : F → S ⊗ F` defines the linear map `u ⊗ f ↦ (u ⊗ 1) C(f)` from `τ ⊗ F` to `(τ ⊗ S) ⊗ F`.
  If `C` commutes with `𝔤𝔩(M|L)` and with the operators of the weights, then so does this map (`stepMap_lineOp`,
  `stepMap_modeEnergy`, `stepMap_lineEnergy`).
* `transposeMap τ S f`: **the transposition of a factor.** A linear map `f : σ → (τ ⊗ S) ⊗ F` gives the linear map from
  `S^* ⊗ σ` to `τ ⊗ F` that maps `s^* ⊗ u` to the component `s` of `f(u)`, with a sign (`signComponent`). It commutes
  with `𝔤𝔩(M|L)` if `f` does (`transposeMap_op`), and it determines `f` (`eq_zero_of_transposeMap`).
* `mem_tensorIn_iff`: the vectors of `V ⊗ F` whose components belong to a subspace `Q` of `F` form the subspace `V ⊗ Q`.
* `finrank_le_sum`: let finitely many linear maps `G_k` map a space `W` to spaces `W_k` of finite dimension. If only the
  zero vector is mapped to zero by all of them, then `dim W ≤ ∑_k dim W_k`. By `exists_finset_injective` it is enough to
  consider finitely many maps of an infinite family, if `W` has a finite dimension.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### Dimensions -/

section Dimension

variable {K V κ : Type*} [Field K] {V' : κ → Type*} [∀ k, AddCommMonoid (V' k)] [∀ k, Module K (V' k)]

/-- The bound for a dimension, for subspaces of a vector space that is given as an additive group. -/
private theorem finrank_le_sum_aux [AddCommGroup V] [Module K V] [Fintype κ] {W : Submodule K V}
    {W' : ∀ k, Submodule K (V' k)} [∀ k, Module.Finite K (W' k)] (G : ∀ k, V →ₗ[K] V' k)
    (h : ∀ k, ∀ f ∈ W, G k f ∈ W' k) (h0 : ∀ f ∈ W, (∀ k, G k f = 0) → f = 0) :
    Module.finrank K W ≤ ∑ k, Module.finrank K (W' k) := by
  let F : W →ₗ[K] ∀ k, W' k := LinearMap.pi fun k => LinearMap.codRestrict (W' k) (G k ∘ₗ W.subtype) fun f => h k f f.2
  have hF : Function.Injective F := (injective_iff_map_eq_zero F).mpr fun f hf => Subtype.ext
    (h0 f f.2 fun k => congrArg Subtype.val (congrFun hf k))
  have : ∀ k, Module.Free K (W' k) := fun k =>
    let := Module.addCommMonoidToAddCommGroup K (M := W' k)
    Module.Free.of_divisionRing K (W' k)
  exact (LinearMap.finrank_le_finrank_of_injective hF).trans (Module.finrank_pi_fintype K).le

/-- The choice of finitely many maps, for subspaces of a vector space that is given as an additive group. -/
private theorem exists_finset_injective_aux [AddCommGroup V] [Module K V] {W : Submodule K V} [Module.Finite K W]
    (G : ∀ k, V →ₗ[K] V' k) (h0 : ∀ f ∈ W, (∀ k, G k f = 0) → f = 0) :
    ∃ s : Finset κ, ∀ f ∈ W, (∀ k ∈ s, G k f = 0) → f = 0 := by
  -- the intersection of all kernels is the intersection of finitely many of them
  obtain ⟨s, hs⟩ := Finset.exists_inf_le fun k => LinearMap.ker (G k ∘ₗ W.subtype)
  refine ⟨s, fun f hf hfs => h0 f hf fun k => LinearMap.mem_ker.mp (hs k (x := ⟨f, hf⟩) ?_)⟩
  exact (Submodule.mem_finsetInf).mpr hfs

variable [AddCommMonoid V] [Module K V]

/-- **A bound for a dimension by linear maps that are jointly injective.** Let the linear maps `G k` map the subspace
`W` to subspaces `W' k` of finite dimension. If only the zero vector of `W` is mapped to zero by all of them, then the
dimension of `W` is at most the sum of the dimensions of the `W' k`. -/
theorem finrank_le_sum [Fintype κ] {W : Submodule K V} {W' : ∀ k, Submodule K (V' k)} [∀ k, Module.Finite K (W' k)]
    (G : ∀ k, V →ₗ[K] V' k) (h : ∀ k, ∀ f ∈ W, G k f ∈ W' k) (h0 : ∀ f ∈ W, (∀ k, G k f = 0) → f = 0) :
    Module.finrank K W ≤ ∑ k, Module.finrank K (W' k) :=
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  finrank_le_sum_aux G h h0

/-- Let a family of linear maps be jointly injective on a subspace `W` of finite dimension. Then finitely many of them
are jointly injective on `W`. -/
theorem exists_finset_injective {W : Submodule K V} [Module.Finite K W] (G : ∀ k, V →ₗ[K] V' k)
    (h0 : ∀ f ∈ W, (∀ k, G k f = 0) → f = 0) : ∃ s : Finset κ, ∀ f ∈ W, (∀ k ∈ s, G k f = 0) → f = 0 :=
  let := Module.addCommMonoidToAddCommGroup K (M := V)
  exists_finset_injective_aux G h0

end Dimension

/-! ### Spaces of equivariant maps -/

section WeightMaps

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J' T : Type*} [AddCommGroup T]
  [Module K T]

/-- **The equivariant maps of the weight `w`** from a representation `σ` of `𝔤𝔩(M|L)` to a space `T` with operators
`O x` for the matrix units `x`, with values in the subspace `P` of `T`: the linear maps `f` with `f(E_x u) = O_x f(u)`,
such that all values are eigenvectors of the operator `E` with the eigenvalue `w`. -/
def weightMaps (O : I × I → Module.End K T) (E : Module.End K T) (P : Submodule K T) (σ : GlRep K p J') (w : ℤ) :
    Submodule K ((J' →₀ K) →ₗ[K] T) where
  carrier := {f | (∀ x u, f (σ.op x u) = O x (f u)) ∧ (∀ u, E (f u) = (w : K) • f u) ∧ ∀ u, f u ∈ P}
  zero_mem' := ⟨fun x u => by simp, fun u => by simp, fun u => zero_mem P⟩
  add_mem' := by
    rintro f g ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun x u => ?_, fun u => ?_, fun u => add_mem (h3 u) (h3' u)⟩
    · rw [LinearMap.add_apply, h1, h1', LinearMap.add_apply, map_add]
    · rw [LinearMap.add_apply, map_add, h2, h2', smul_add]
  smul_mem' := by
    rintro c f ⟨h1, h2, h3⟩
    refine ⟨fun x u => ?_, fun u => ?_, fun u => P.smul_mem c (h3 u)⟩
    · rw [LinearMap.smul_apply, h1, LinearMap.smul_apply, map_smul]
    · rw [LinearMap.smul_apply, map_smul, h2, smul_comm]

variable {O : I × I → Module.End K T} {E : Module.End K T} {P : Submodule K T} {σ : GlRep K p J'} {w : ℤ}

/-- **Composition with a map of the target.** Let the linear map `g : T → T'` commute with the operators `O x` on `P`,
and let `g E = (E' + c) g` on `P` for a number `c`. If `f` is an equivariant map of the weight `w` with values in `P`,
then `g ∘ f` is an equivariant map of the weight `w - c`. -/
theorem comp_mem_weightMaps {T' : Type*} [AddCommGroup T'] [Module K T'] {O' : I × I → Module.End K T'}
    {E' : Module.End K T'} {P' : Submodule K T'} {g : T →ₗ[K] T'} {c : ℤ} (hO : ∀ x, ∀ t ∈ P, g (O x t) = O' x (g t))
    (hE : ∀ t ∈ P, g (E t) = E' (g t) + (c : K) • g t) (hP : ∀ t ∈ P, g t ∈ P') {f : (J' →₀ K) →ₗ[K] T}
    (hf : f ∈ weightMaps O E P σ w) : g ∘ₗ f ∈ weightMaps O' E' P' σ (w - c) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x u => ?_, fun u => ?_, fun u => hP _ (h3 u)⟩
  · rw [LinearMap.comp_apply, h1, hO x _ (h3 u), LinearMap.comp_apply]
  · rw [LinearMap.comp_apply, eq_sub_of_add_eq (hE _ (h3 u)).symm, h2, map_smul, ← sub_smul, Int.cast_sub]

/-- **Composition with a map of the source.** A linear map `h : σ' → σ` that commutes with the matrix units maps
equivariant maps from `σ` to equivariant maps from `σ'`. -/
theorem comp_mem_weightMaps' {J'' : Type*} {σ' : GlRep K p J''} {h : (J'' →₀ K) →ₗ[K] (J' →₀ K)}
    (hh : ∀ x u, h (σ'.op x u) = σ.op x (h u)) {f : (J' →₀ K) →ₗ[K] T} (hf : f ∈ weightMaps O E P σ w) :
    f ∘ₗ h ∈ weightMaps O E P σ' w := by
  obtain ⟨h1, h2, h3⟩ := hf
  exact ⟨fun x u => by rw [LinearMap.comp_apply, hh, h1, LinearMap.comp_apply], fun u => h2 (h u), fun u => h3 (h u)⟩

/-- A family of vectors is an equivariant family of the weight `w` in the sense of `weightFamilies` if and only if the
corresponding linear map is an equivariant map of the weight `w`. -/
theorem mem_weightFamilies_iff {Φ : J' → T} : Φ ∈ weightFamilies O E σ w ↔
    Finsupp.linearCombination K Φ ∈ weightMaps O E ⊤ σ w := by
  have h0 : ∀ j c, Finsupp.linearCombination K Φ (Finsupp.single j c) = c • Φ j := fun j c =>
    Finsupp.linearCombination_single K c j
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun x u => ?_, fun u => ?_, fun u => Submodule.mem_top⟩
    · induction u using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add u v hu hv => simp only [map_add, hu, hv]
      | single j c => rw [op_single, map_smul, h0, map_smul, h1]
    · induction u using Finsupp.induction_linear with
      | zero => simp only [map_zero, smul_zero]
      | add u v hu hv => simp only [map_add, hu, hv, smul_add]
      | single j c => rw [h0, map_smul, h2, smul_comm]
  · rintro ⟨h1, h2, -⟩
    refine ⟨fun x j => ?_, fun j => ?_⟩
    · have h := h1 x (Finsupp.single j 1)
      rw [op_single, one_smul, h0, one_smul] at h
      exact h.symm
    · have h := h2 (Finsupp.single j 1)
      rwa [h0, one_smul] at h

end WeightMaps

/-! ### The free fields for the line spaces -/

section Line

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}

variable (n) in
/-- **The equivariant maps of the weight `w` from `σ` to `τ ⊗ F'`**, where `F'` consists of the polynomials in the
letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ D` and `y_a₍₋ᵢ₎` with `i ≤ E`. The basis vector `j` of `τ` has the weight `k j`.
-/
def lineMaps (τ : GlRep K p J) (k : J → ℤ) (σ : GlRep K p J') (w : ℤ) (D E : ℕ) :
    Submodule K ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) :=
  weightMaps (T := (J →₀ K) ⊗[K] LineFree K n p) (lineOp n τ) (lineEnergy n p k)
    (tensorIn _ (letterSpan (commOPE K (linePar n p)) (lineModes I n D E))) σ w

/-- **The spaces `lineMaps` have finite dimensions**, if the bases of `τ` and `σ` are finite. -/
instance finite_lineMaps [Finite I] [Finite J] [Finite J'] {τ : GlRep K p J} {k : J → ℤ} {σ : GlRep K p J'} {w : ℤ}
    {D E : ℕ} : Module.Finite K (lineMaps n τ k σ w D E) := by
  let e := Finsupp.llift ((J →₀ K) ⊗[K] LineFree K n p) K K J'
  let G : lineMaps n τ k σ w D E →ₗ[K] lineInv n τ k σ w :=
    LinearMap.codRestrict _ (e.symm.toLinearMap ∘ₗ (lineMaps n τ k σ w D E).subtype) fun f => by
      refine mem_weightFamilies_iff.mpr ?_
      have h1 : Finsupp.linearCombination K (e.symm f.1) = f.1 := e.apply_symm_apply f.1
      change Finsupp.linearCombination K (e.symm f.1) ∈ _
      rw [h1]
      exact ⟨f.2.1, f.2.2.1, fun u => Submodule.mem_top⟩
  refine Module.Finite.of_injective G fun f g h => Subtype.ext (e.symm.injective ?_)
  exact congrArg Subtype.val h

/-- **The equivariant maps without letters.** There is a linear map that maps the equivariant maps of the weight `w`
from `σ` to `τ ⊗ F` that do not contain letters injectively to the equivariant maps of the weight `w` from `σ` to `τ`.
-/
theorem exists_lineMaps_zero_injective (τ : GlRep K p J) (k : J → ℤ) (σ : GlRep K p J') (w : ℤ) :
    ∃ G : ((J' →₀ K) →ₗ[K] (J →₀ K) ⊗[K] LineFree K n p) →ₗ[K] ((J' →₀ K) →ₗ[K] (J →₀ K)),
      ∀ f ∈ lineMaps n τ k σ w 0 0, G f ∈ weightMaps τ.op (wtOp K k) ⊤ σ w ∧ (G f = 0 → f = 0) := by
  -- the linear map `u ⊗ |0⟩ ↦ u`
  obtain ⟨ε, hε, -⟩ := (commOPE_isLie (R := K) (linePar n p)).exists_counit
  let g : (J →₀ K) ⊗[K] LineFree K n p →ₗ[K] (J →₀ K) :=
    (TensorProduct.rid K _).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ε
  have hg : ∀ u, g (u ⊗ₜ Voa.vac _) = u := fun u => by
    change ε (Voa.vac _) • u = u
    rw [hε, one_smul]
  -- without letters there are only the vectors `u ⊗ |0⟩`
  have h1 : ∀ t ∈ tensorIn (J →₀ K) (letterSpan (commOPE K (linePar n p)) (lineModes I n 0 0)),
      ∃ u : J →₀ K, t = u ⊗ₜ Voa.vac _ := fun t ht => by
    rw [lineModes_zero, letterSpan_empty] at ht
    refine tensorIn_le (S := LinearMap.range ((TensorProduct.mk K (J →₀ K) (LineFree K n p)).flip (Voa.vac _)))
      (fun u f hf => ?_) ht |>.imp fun u hu => hu.symm
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hf
    exact ⟨a • u, TensorProduct.smul_tmul a u _⟩
  refine ⟨LinearMap.compRight K g, fun f hf => ⟨?_, fun h2 => LinearMap.ext fun v => ?_⟩⟩
  · have h2 := comp_mem_weightMaps (g := g) (c := 0) (O' := τ.op) (E' := wtOp K k) (P' := ⊤) (fun x t ht => ?_)
      (fun t ht => ?_) (fun _ _ => Submodule.mem_top) hf
    · rwa [sub_zero] at h2
    · obtain ⟨u, rfl⟩ := h1 t ht
      rw [lineOp_tmul, lineDer_vac, TensorProduct.tmul_zero, add_zero, hg, hg]
    · obtain ⟨u, rfl⟩ := h1 t ht
      rw [lineEnergy_tmul, Weight.energy_vac, TensorProduct.tmul_zero, add_zero, hg, hg, Int.cast_zero, zero_smul,
        add_zero]
  · obtain ⟨u, hu⟩ := h1 _ (hf.2.2 v)
    have h3 : g (f v) = 0 := LinearMap.congr_fun h2 v
    rw [hu, hg] at h3
    rw [hu, h3, TensorProduct.zero_tmul]
    rfl

end Line

/-! ### The letters that occur for a given weight -/

section Weights

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}

omit [Algebra ℚ K] in
/-- A vector belongs to the subspace `V ⊗ Q` of `V ⊗ F` if and only if all its components belong to `Q`. -/
theorem mem_tensorIn_iff {F : Type*} [AddCommGroup F] [Module K F] {Q : Submodule K F} {z : (J →₀ K) ⊗[K] F} :
    z ∈ tensorIn (J →₀ K) Q ↔ ∀ i, tensorCoord i z ∈ Q := by
  classical
  refine ⟨fun hz i => (tensorIn_le fun u f hf => ?_ : tensorIn (J →₀ K) Q ≤ Q.comap (tensorCoord i)) hz, fun h => ?_⟩
  · rw [Submodule.mem_comap, tensorCoord_tmul]
    exact Q.smul_mem _ hf
  -- the vector is the sum of the vectors `j ⊗ z_j`
  have h1 : ∀ z : (J →₀ K) ⊗[K] F, ∃ s : Finset J, z = ∑ j ∈ s, Finsupp.single j (1 : K) ⊗ₜ tensorCoord j z := by
    intro z
    let y := TensorProduct.finsuppScalarLeft K F J z
    refine ⟨y.support, (TensorProduct.finsuppScalarLeft K F J).injective ?_⟩
    have h2 : ∀ j, y j = tensorCoord j z := fun j => TensorProduct.finsuppScalarLeft_apply z j
    rw [map_sum]
    refine (Finsupp.sum_single y).symm.trans (Finset.sum_congr rfl fun j _ => ?_)
    rw [TensorProduct.finsuppScalarLeft_apply_tmul, Finsupp.sum_single_index (by simp), one_smul, h2]
  obtain ⟨s, hs⟩ := h1 z
  rw [hs]
  exact sum_mem fun j _ => tmul_mem_tensorIn _ (h j)

omit [DecidableEq I] in
/-- The letters of a polynomial of the weight `N` have at most the weight `N`. -/
private theorem mem_letterSpan_of_energy {N : ℤ} {v : LineFree K n p} (hv : (lineWeight K n p).energy v = (N : K) • v)
    {D E : ℕ} (hD : N ≤ D) (hE : N < n + E) : v ∈ letterSpan (commOPE K (linePar n p)) (lineModes I n D E) := by
  have : CharZero K := algebraRat.charZero K
  set W := lineWeight K n p
  obtain hN | hN := lt_or_ge N 0
  · -- there are no vectors of negative weight
    have h1 := Module.End.mem_eigenspace_iff.mpr hv
    rw [W.eigenspace_eq_bot fun a ha => ?_] at h1
    · rw [(Submodule.mem_bot K).mp h1]
      exact zero_mem _
    · have h2 : (a : ℤ) = N := by exact_mod_cast ha
      omega
  · obtain ⟨N, rfl⟩ := Int.eq_ofNat_of_zero_le hN
    have h1 : v ∈ W.wtSpace N := W.mem_wtSpace.mpr (by exact_mod_cast hv)
    rw [W.wtSpace_eq_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨l, ⟨hl, hl'⟩, rfl⟩
    refine ⟨l, ?_, rfl⟩
    -- the weights of the letters are natural numbers
    have h0 : ∀ (a : Fin n ⊕ (I ⊕ I)) (i : ℤ), i < 0 → W.deg a i = W.wt a - (i + 1) := fun a i _ => by
      change ((W.wt a : ℕ) : ℤ) - ((1 : ℕ) : ℤ) * (i + 1) = _
      push_cast
      ring
    have h2 : ∀ l : List ((Fin n ⊕ (I ⊕ I)) × ℤ), (∀ x ∈ l, x.2 < 0) →
        0 ≤ wordDeg W.deg l ∧ ∀ x ∈ l, W.deg x.1 x.2 ≤ wordDeg W.deg l := by
      intro l hl
      induction l with
      | nil => exact ⟨le_rfl, by simp⟩
      | cons x l ih =>
        obtain ⟨h3, h4⟩ := List.forall_mem_cons.mp hl
        obtain ⟨h5, h6⟩ := ih h4
        have h7 := h0 x.1 x.2 h3
        rw [wordDeg_cons]
        refine ⟨by omega, List.forall_mem_cons.mpr ⟨by omega, fun y hy => (h6 y hy).trans (by omega)⟩⟩
    rintro ⟨a, i⟩ hx
    have h3 : i < 0 := hl _ hx
    have h4 := (h2 l hl).2 _ hx
    rw [hl', h0 a i h3] at h4
    refine ⟨h3, ?_⟩
    rcases a with k | a | a
    · have h5 : (W.wt (.inl k) : ℤ) = k + 1 := rfl
      dsimp only [Sum.elim_inl]
      omega
    · have h5 : (W.wt (.inr (.inl a)) : ℤ) = 1 := rfl
      dsimp only [Sum.elim_inl, Sum.elim_inr]
      omega
    · have h5 : (W.wt (.inr (.inr a)) : ℤ) = n := rfl
      dsimp only [Sum.elim_inr]
      omega

/-- **The letters that occur for the weight `w`.** If the weights `k j` are not negative, then an equivariant map of the
weight `w` contains only letters `t_k₍₋ᵢ₎`, `x_a₍₋ᵢ₎` with `i ≤ w` and `y_a₍₋ᵢ₎` with `n - 1 + i ≤ w`. So for `D ≥ w`
and `n + E > w` the dimension of the space of the equivariant maps of the weight `w` is at most the dimension of the
space `lineMaps n τ k σ w D E` for a restricted set of letters. -/
theorem finrank_lineInv_le_lineMaps [Finite I] [Finite J] [Finite J'] {τ : GlRep K p J} {k : J → ℤ}
    (hk : ∀ j, 0 ≤ k j) {σ : GlRep K p J'} {w : ℤ} {D E : ℕ} (hD : w ≤ D) (hE : w < n + E) :
    Module.finrank K (lineInv n τ k σ w) ≤ Module.finrank K (lineMaps n τ k σ w D E) := by
  let e := Finsupp.llift ((J →₀ K) ⊗[K] LineFree K n p) K K J'
  refine (finrank_le_sum (κ := Unit) (W' := fun _ => lineMaps n τ k σ w D E) (fun _ => e.toLinearMap)
    (fun _ Φ hΦ => ?_) fun Φ _ h0 => e.map_eq_zero_iff.mp (h0 ())).trans (by simp)
  change Finsupp.linearCombination K Φ ∈ _
  obtain ⟨h1, h2, -⟩ := mem_weightFamilies_iff.mp hΦ
  refine ⟨h1, h2, fun u => ?_⟩
  rw [Finsupp.linearCombination_apply]
  refine Submodule.finsuppSum_mem _ _ _ _ fun j _ => Submodule.smul_mem _ _ (mem_tensorIn_iff.mpr fun i => ?_)
  have := hk i
  exact mem_letterSpan_of_energy (energy_tensorCoord hΦ j i) (by omega) (by omega)

end Weights

/-! ### From the letters to the first factor -/

section StepMap

variable {K : Type*} [Field K] {J B F : Type*} [AddCommGroup F] [Module K F]

variable (K J B F) in
/-- The linear map `u ⊗ (t ⊗ f) ↦ (u ⊗ t) ⊗ f`. -/
def assocPair : (J →₀ K) ⊗[K] ((B →₀ K) ⊗[K] F) →ₗ[K] ((J × B) →₀ K) ⊗[K] F :=
  (finsuppTensorFinsupp' K J B).toLinearMap.rTensor F ∘ₗ
    (TensorProduct.assoc K (J →₀ K) (B →₀ K) F).symm.toLinearMap

/-- The value on pure tensors. -/
theorem assocPair_tmul (u : J →₀ K) (t : B →₀ K) (f : F) : assocPair K J B F (u ⊗ₜ (t ⊗ₜ f)) = coordTensor u t ⊗ₜ f :=
    rfl

/-- **The step map** `u ⊗ f ↦ (u ⊗ 1) C(f)` from `V ⊗ F` to `(V ⊗ S) ⊗ F` for a linear map `C : F → S ⊗ F`. -/
def stepMap (C : F →ₗ[K] (B →₀ K) ⊗[K] F) : (J →₀ K) ⊗[K] F →ₗ[K] ((J × B) →₀ K) ⊗[K] F :=
  assocPair K J B F ∘ₗ C.lTensor (J →₀ K)

/-- The value on pure tensors. -/
theorem stepMap_tmul (C : F →ₗ[K] (B →₀ K) ⊗[K] F) (u : J →₀ K) (f : F) :
    stepMap C (u ⊗ₜ f) = assocPair K J B F (u ⊗ₜ C f) := rfl

/-- The components of the image of a vector `z` under the step map are the components of the vectors `C(z_j)`, where
`z = ∑_j j ⊗ z_j`. -/
private theorem tensorCoord_stepMap (C : F →ₗ[K] (B →₀ K) ⊗[K] F) (j : J) (s : B) (z : (J →₀ K) ⊗[K] F) :
    tensorCoord (j, s) (stepMap C z) = tensorCoord s (C (tensorCoord j z)) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [stepMap_tmul, tensorCoord_tmul, map_smul, map_smul]
    generalize C f = y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, TensorProduct.tmul_add, hx, hy, smul_add]
    | tmul t f => rw [assocPair_tmul, tensorCoord_tmul, tensorCoord_tmul, coordTensor_apply, mul_smul]

/-- Let the maps `C b` be jointly injective. Then the step maps are jointly injective. -/
theorem eq_zero_of_stepMap {β : Type*} {B : β → Type*} {C : ∀ b, F →ₗ[K] (B b →₀ K) ⊗[K] F}
    (hC : ∀ f, (∀ b, C b f = 0) → f = 0) {z : (J →₀ K) ⊗[K] F} (hz : ∀ b, stepMap (C b) z = 0) : z = 0 :=
  eq_zero_of_tensorCoord fun j => hC _ fun b => eq_zero_of_tensorCoord fun s => by
    rw [← tensorCoord_stepMap, hz, map_zero]

/-- If `C` maps `Q` to `S ⊗ Q'`, then the step map maps `V ⊗ Q` to `(V ⊗ S) ⊗ Q'`. -/
theorem stepMap_mem {C : F →ₗ[K] (B →₀ K) ⊗[K] F} {Q Q' : Submodule K F} (hC : ∀ f ∈ Q, C f ∈ tensorIn _ Q')
    {z : (J →₀ K) ⊗[K] F} (hz : z ∈ tensorIn _ Q) : stepMap C z ∈ tensorIn _ Q' := by
  refine tensorIn_le (S := (tensorIn _ Q').comap (stepMap C)) (fun u f hf => ?_) hz
  rw [Submodule.mem_comap, stepMap_tmul]
  exact tensorIn_le (S := (tensorIn _ Q').comap (assocPair K J B F ∘ₗ TensorProduct.mk K (J →₀ K) _ u))
    (fun t g hg => tmul_mem_tensorIn _ hg) (hC f hf)

end StepMap

section LineStep

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J B : Type*}
  {C : LineFree K n p →ₗ[K] (B →₀ K) ⊗[K] LineFree K n p}

/-- **The step map commutes with `𝔤𝔩(M|L)`**, if the map `C` commutes with `𝔤𝔩(M|L)`. -/
theorem stepMap_lineOp (τ : GlRep K p J) {X : GlRep K p B} {x : I × I}
    (hC : ∀ f, C (lineDer K n p x f) = lineOp n X x (C f)) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    stepMap C (lineOp n τ x z) = lineOp n (τ.tensor X) x (stepMap C z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [lineOp_tmul, map_add, stepMap_tmul, stepMap_tmul, stepMap_tmul, hC]
    generalize C f = y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
      rw [← hx, ← hy]
      abel
    | tmul t g =>
      rw [lineOp_tmul, TensorProduct.tmul_add, map_add, assocPair_tmul, assocPair_tmul, assocPair_tmul, assocPair_tmul,
        lineOp_tmul, tensor_op, tensor_signOp, TensorProduct.add_tmul, add_assoc]

omit [DecidableEq I] in
/-- **The step map is compatible with the operators of the weights**, if this is true for the map `C`. The basis vector
`j ⊗ s` of `τ ⊗ S` has the weight `k j + k' s`, and the letters have the weights `δ`. -/
theorem stepMap_modeEnergy {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {k : J → ℤ} {k' : B → ℤ}
    (hC : ∀ f, C (degOp (commOPE_isDegree δ) f) = modeEnergy n p δ k' (C f)) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    stepMap C (modeEnergy n p δ k z) = modeEnergy n p δ (fun x : J × B => k x.1 + k' x.2) (stepMap C z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [modeEnergy_tmul, map_add, stepMap_tmul, stepMap_tmul, stepMap_tmul, hC]
    generalize C f = y
    induction y using TensorProduct.inductionOn with
    | add x y hx hy =>
      simp only [map_add, TensorProduct.tmul_add] at hx hy ⊢
      rw [← hx, ← hy]
      abel
    | tmul t g =>
      have h1 : wtOp K (fun x : J × B => k x.1 + k' x.2) (coordTensor u t) =
          coordTensor (wtOp K k u) t + coordTensor u (wtOp K k' t) := by
        ext ⟨j, s⟩
        rw [wtOp_apply, coordTensor_apply, Finsupp.add_apply, coordTensor_apply, coordTensor_apply, wtOp_apply,
          wtOp_apply]
        push_cast
        ring
      rw [modeEnergy_tmul, TensorProduct.tmul_add, map_add, assocPair_tmul, assocPair_tmul, assocPair_tmul,
        assocPair_tmul, modeEnergy_tmul, h1, TensorProduct.add_tmul, add_assoc]

omit [DecidableEq I] in
/-- The step map is compatible with the operators of the weights for the weights `lineWeight` of the letters, if this is
true for the map `C`. The basis vector `j ⊗ s` of `τ ⊗ S` has the weight `k j + k' s`. -/
theorem stepMap_lineEnergy {k : J → ℤ} {k' : B → ℤ}
    (hC : ∀ f, C ((lineWeight K n p).energy f) = lineEnergy n p k' (C f)) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    stepMap C (lineEnergy n p k z) = lineEnergy n p (fun x : J × B => k x.1 + k' x.2) (stepMap C z) :=
  stepMap_modeEnergy (δ := (lineWeight K n p).deg) hC z

/-- Let `g : τ → τ₁` be a homomorphism of representations. Then `g ⊗ 1` commutes with the action of `𝔤𝔩(M|L)` on the
tensor products with `F`. -/
theorem map_lineOp {J₁ : Type*} {τ : GlRep K p J} {τ₁ : GlRep K p J₁} {g : (J →₀ K) →ₗ[K] (J₁ →₀ K)} (hg : τ.IsHom τ₁ g)
    (x : I × I) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map g LinearMap.id (lineOp n τ x z) = lineOp n τ₁ x (TensorProduct.map g LinearMap.id z) := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul u f =>
    rw [lineOp_tmul, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul, lineOp_tmul,
      hg.map_op, hg.map_signOp]
    rfl

omit [DecidableEq I] in
/-- Let the linear map `g` of the first factors lower the weights by the constant `c`. Then so does `g ⊗ 1`. -/
theorem map_lineEnergy {J₁ : Type*} {k : J → ℤ} {k₁ : J₁ → ℤ} {c : ℤ} {g : (J →₀ K) →ₗ[K] (J₁ →₀ K)}
    (hg : ∀ u, g (wtOp K k u) = wtOp K k₁ (g u) + (c : K) • g u) (z : (J →₀ K) ⊗[K] LineFree K n p) :
    TensorProduct.map g LinearMap.id (lineEnergy n p k z) =
      lineEnergy n p k₁ (TensorProduct.map g LinearMap.id z) + (c : K) • TensorProduct.map g LinearMap.id z :=
  map_modeEnergy (δ := (lineWeight K n p).deg) hg z

end LineStep

/-! ### From the first factor to the source -/

section Transpose

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J J' B F : Type*} [AddCommGroup F]
  [Module K F] (τ : GlRep K p J) (S : GlRep K p B)

/-- The component of a vector of `(τ ⊗ S) ⊗ F` that belongs to the basis vector `s` of `S`, with the sign
`(-1)^(|s||u|)` for a vector `u` of `τ`. -/
def signComponent (s : B) : ((J × B) →₀ K) ⊗[K] F →ₗ[K] (J →₀ K) ⊗[K] F :=
  TensorProduct.map (τ.signOp (S.par s) ∘ₗ sliceL (Finsupp.lapply s)) LinearMap.id

/-- The components of a pure tensor. -/
theorem signComponent_tmul (s : B) (v : J →₀ K) (t : B →₀ K) (f : F) :
    signComponent τ S s (coordTensor v t ⊗ₜ[K] f) = t s • τ.signOp (S.par s) v ⊗ₜ[K] f := by
  rw [signComponent, TensorProduct.map_tmul, LinearMap.comp_apply, sliceL_coordTensor, map_smul]
  rfl

/-- The coordinates of the components. -/
theorem tensorCoord_signComponent (s : B) (j : J) (z : ((J × B) →₀ K) ⊗[K] F) :
    tensorCoord j (signComponent τ S s z) =
      Parity.koszulSign K (S.par s) (τ.par j) • tensorCoord (j, s) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy, smul_add]
  | tmul u f =>
    rw [signComponent, TensorProduct.map_tmul, tensorCoord_tmul, tensorCoord_tmul, LinearMap.comp_apply, signOp_apply,
      sliceL_lapply, mul_smul]
    rfl

/-- A vector is zero if all its components are zero. -/
theorem eq_zero_of_signComponent {z : ((J × B) →₀ K) ⊗[K] F} (h : ∀ s, signComponent τ S s z = 0) : z = 0 :=
  eq_zero_of_tensorCoord fun ⟨j, s⟩ => by
    have h1 := tensorCoord_signComponent τ S s j z
    rw [h s, map_zero] at h1
    have h2 := congrArg (Parity.koszulSign K (S.par s) (τ.par j) • ·) h1
    simp only [smul_zero, smul_smul, Parity.koszulSign_mul_self, one_smul] at h2
    exact h2.symm

/-- **The transposition of a factor.** For a linear map `f : σ → (τ ⊗ S) ⊗ F` this is the linear map `S^* ⊗ σ → τ ⊗ F`
that maps `s^* ⊗ u` to the component `s` of `f(u)`, with the sign of `signComponent`. -/
def transposeMap : ((J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F) →ₗ[K] ((B × J') →₀ K) →ₗ[K] (J →₀ K) ⊗[K] F :=
  (Finsupp.llift ((J →₀ K) ⊗[K] F) K K (B × J')).toLinearMap ∘ₗ LinearMap.pi fun x : B × J' =>
    signComponent τ S x.1 ∘ₗ LinearMap.applyₗ (Finsupp.single x.2 1)

variable {τ S}

/-- The value of the transposed map on `s^* ⊗ u`. -/
theorem transposeMap_pair (f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F) (s : B) (a : K) (u : J' →₀ K) :
    transposeMap τ S f (coordTensor (Finsupp.single s a) u) = a • signComponent τ S s (f u) := by
  have h1 : ∀ x : B × J', transposeMap τ S f (Finsupp.single x 1) =
      signComponent τ S x.1 (f (Finsupp.single x.2 1)) := fun x =>
    (Finsupp.linearCombination_single K 1 x).trans (one_smul K _)
  induction u using Finsupp.induction_linear with
  | zero => rw [coordTensor_zero_right]; simp only [map_zero, smul_zero]
  | add u v hu hv => rw [coordTensor_add_right]; simp only [map_add, hu, hv, smul_add]
  | single j c =>
    have h2 : Finsupp.single (s, j) (a * c) = (a * c) • Finsupp.single (s, j) (1 : K) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    have h3 : Finsupp.single j c = c • Finsupp.single j (1 : K) := by rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [coordTensor_single, h2, map_smul, h1, h3, map_smul, map_smul, mul_smul]

/-- The values of the transposed map belong to a subspace that contains all components of the values of the map. -/
theorem transposeMap_mem {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F} {U : Submodule K ((J →₀ K) ⊗[K] F)}
    (h : ∀ s u, signComponent τ S s (f u) ∈ U) (v : (B × J') →₀ K) : transposeMap τ S f v ∈ U := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem U
  | add u v hu hv => rw [map_add]; exact add_mem hu hv
  | single x a =>
    have h1 : Finsupp.single x a = coordTensor (Finsupp.single x.1 a) (Finsupp.single x.2 1) := by
      rw [coordTensor_single, mul_one]
    rw [h1, transposeMap_pair]
    exact U.smul_mem a (h _ _)

/-- A linear map is zero if the transposed map is zero. -/
theorem eq_zero_of_transposeMap {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] F} (h : transposeMap τ S f = 0) :
    f = 0 :=
  LinearMap.ext fun u => (eq_zero_of_signComponent τ S fun s => by
    have h1 := transposeMap_pair (τ := τ) (S := S) f s 1 u
    rw [h, one_smul] at h1
    exact h1.symm : f u = 0)

end Transpose

section TransposeLine

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' B : Type*}
  [Fintype B] {τ : GlRep K p J} {S : GlRep K p B}

/-- The components of the image of a vector under a matrix unit `E`: up to a sign the component `s` of `E z` is
`E` applied to the component `s` of `z`, plus the sum of the components `i` with the coefficients of `E` on `S`. -/
theorem signComponent_lineOp (s : B) (x : I × I) (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    signComponent τ S s (lineOp n (τ.tensor S) x z) =
      Parity.koszulSign K (p x.1 + p x.2) (S.par s) • lineOp n τ x (signComponent τ S s z) +
        ∑ i, S.act x i s • signComponent τ S i z := by
  classical
  induction z using TensorProduct.inductionOn with
  | add y z hy hz =>
    simp only [map_add, hy, hz, smul_add, Finset.sum_add_distrib]
    abel
  | tmul w f =>
    induction w using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      simp only [TensorProduct.add_tmul, map_add, hv, hw, smul_add, Finset.sum_add_distrib]
      abel
    | single ji c =>
      obtain ⟨j, i⟩ := ji
      have h1 : Finsupp.single (j, i) c = coordTensor (Finsupp.single j c) (Finsupp.single i 1) := by
        rw [coordTensor_single, mul_one]
      rw [h1]
      generalize Finsupp.single j c = v
      -- only the component `i` of the vector is not zero
      have h2 : ∑ i', S.act x i' s • signComponent τ S i' (coordTensor v (Finsupp.single i (1 : K)) ⊗ₜ[K] f) =
          S.act x i s • τ.signOp (S.par i) v ⊗ₜ[K] f := by
        rw [Finset.sum_eq_single i]
        · rw [signComponent_tmul, Finsupp.single_eq_same, one_smul]
        · intro i' _ hi'
          rw [signComponent_tmul, Finsupp.single_eq_of_ne hi', zero_smul, smul_zero]
        · exact fun h => absurd (Finset.mem_univ i) h
      have h3 : S.act x i s • τ.signOp (S.par s) (τ.signOp (p x.1 + p x.2) v) ⊗ₜ[K] f =
          S.act x i s • τ.signOp (S.par i) v ⊗ₜ[K] f := by
        by_cases h4 : S.act x i s = 0
        · rw [h4, zero_smul, zero_smul]
        · rw [signOp_signOp, S.act_par x i s (Finsupp.mem_support_iff.mpr h4), Parity.add_comm, ← Parity.add_assoc,
            Parity.add_self, Parity.even_add]
      have h4 : S.op x (Finsupp.single i 1) s = S.act x i s := by rw [op_single, one_smul]
      rw [h2, lineOp_tmul, tensor_op, tensor_signOp, TensorProduct.add_tmul, map_add, map_add, signComponent_tmul,
        signComponent_tmul, signComponent_tmul, signComponent_tmul, h4, h3, signOp_apply, (lineOp n τ x).map_smul,
        lineOp_tmul, op_signOp, signOp_signOp, signOp_signOp, Parity.add_comm (S.par s)]
      simp only [← TensorProduct.smul_tmul', smul_add, smul_smul]
      have h5 := Parity.koszulSign_mul_self K (p x.1 + p x.2) (S.par s)
      have h6 : Parity.koszulSign K (p x.1 + p x.2) (S.par s) * (Finsupp.single i (1 : K) s *
          Parity.koszulSign K (S.par s) (p x.1 + p x.2)) = Finsupp.single i (1 : K) s := by
        rw [Parity.koszulSign_comm K (S.par s)]
        linear_combination Finsupp.single i (1 : K) s * h5
      rw [h6]
      exact add_right_comm _ _ _

omit [Fintype B] in
/-- The components of the image of a vector under the operator of the weight: the component `s` of the weight of `z`
is the weight of the component `s` of `z`, plus the weight `κS s` of the basis vector `s` of `S`. -/
theorem signComponent_modeEnergy (δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ) (k : J → ℤ) (κS : B → ℤ) (s : B)
    (z : ((J × B) →₀ K) ⊗[K] LineFree K n p) :
    signComponent τ S s (modeEnergy n p δ (fun x : J × B => k x.1 + κS x.2) z) =
      modeEnergy n p δ k (signComponent τ S s z) + (κS s : K) • signComponent τ S s z :=
  map_modeEnergy (g := τ.signOp (S.par s) ∘ₗ sliceL (Finsupp.lapply s)) (k₁ := k) (c := κS s) (fun u => by
    ext j
    rw [LinearMap.comp_apply, LinearMap.comp_apply, signOp_apply, sliceL_lapply, wtOp_apply, Finsupp.add_apply,
      wtOp_apply, signOp_apply, sliceL_lapply, Finsupp.smul_apply, signOp_apply, sliceL_lapply, smul_eq_mul]
    push_cast
    ring) z

omit [Algebra ℚ K] in
/-- For a sign `c` one has `c (c a + b - b) = a`. -/
private theorem smul_smul_add_sub {T : Type*} [AddCommGroup T] [Module K T] {c : K} (hc : c * c = 1) (a b : T) :
    c • (c • a + b - b) = a := by
  rw [add_sub_cancel_right, smul_smul, hc, one_smul]

/-- **The transposed map commutes with `𝔤𝔩(M|L)`**, if the map commutes with `𝔤𝔩(M|L)`. -/
theorem transposeMap_op {σ : GlRep K p J'} {f : (J' →₀ K) →ₗ[K] ((J × B) →₀ K) ⊗[K] LineFree K n p} {x : I × I}
    (hf : ∀ u, f (σ.op x u) = lineOp n (τ.tensor S) x (f u)) (v : B × J' →₀ K) :
    transposeMap τ S f ((S.dual.tensor σ).op x v) = lineOp n τ x (transposeMap τ S f v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add u v hu hv => simp only [map_add, hu, hv]
  | single y c =>
    have h1 : Finsupp.single y c = coordTensor (Finsupp.single y.1 1) (Finsupp.single y.2 c) := by
      rw [coordTensor_single, one_mul]
    rw [h1, dual_tensor_op, map_smul, map_sub, map_sum, transposeMap_pair, transposeMap_pair, one_smul, one_smul, hf,
      signComponent_lineOp]
    simp only [map_smul, transposeMap_pair, one_smul]
    exact smul_smul_add_sub (T := (J →₀ K) ⊗[K] LineFree K n p) (Parity.koszulSign_mul_self K _ _) _ _

end TransposeLine

end W1Infinity.BRST

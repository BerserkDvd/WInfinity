module

public import W1Infinity.BRST.SpectralFlow.Count.DimensionBounds

/-!
# Equivariant maps with weights on the source

The spaces `weightMaps O E P σ w` of `W1Infinity.BRST.LineOperators.Count.EquivariantMaps` consist of the equivariant
maps from a representation `σ` to a space `T` all of whose values are eigenvectors of the weight operator `E` with one
eigenvalue `w`. In `BiCount`, for a third label `ν` with `k > 0` cells on the diagonal `N - M`, the source has weights
of its own: the representation `σ` of `𝔤𝔩(M|L)` has `k` broken rows with flows, and the maps have to commute only with
the subalgebra `𝔤𝔩(M - k|L)` of the unbroken rows. A basis vector `j` of the source then has a weight `κ j`, and a map
*of the weight `w`* maps it to an eigenvector of `E` with the eigenvalue `w + κ j`.

* `srcWeightMaps O E P σ κ w`: the equivariant maps `f` with values in `P` such that `E (f u) = f (κ u) + w f u`, where
  `κ` also denotes the operator that multiplies the basis vector `j` by `κ j` (`wtOp`).
* `srcWeightMaps_const`: for a constant `κ = c` these are the maps of `weightMaps` of the weight `w + c`.
* `comp_mem_srcWeightMaps`, `comp_mem_srcWeightMaps'`: composition with maps of the target and of the source.
* `DimLE.of_srcLineShift`, `DimLE.of_srcTarget`, `DimLE.of_srcSource`: the bounds of `DimensionBounds` for a change of
  the modes of the letters, an isomorphism of the first factor of the target, and an isomorphism of the source that
  preserves the weights.
* `DimLE.of_embedding`, `DimLE.finite`, `DimLE.finrank_le`, `DimLE.eq_bot`: a bound by a set `A` gives a bound by every
  set into which `A` embeds; a bound by a finite set gives a space of finite dimension, with the dimension at most the
  number of the elements, and a bound by the empty set gives the zero space.

*Proofs.* As for `weightMaps`: the condition on the weights is linear in `f`, and compositions with maps that commute
with the operators preserve it. For `DimLE.finite`: a space of infinite dimension contains subspaces of every finite
dimension.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE GlRep
open scoped TensorProduct

/-! ### The spaces -/

section Def

variable {K : Type*} [Field K] {I : Type*} [DecidableEq I] {p : I → Parity} {J' T : Type*} [AddCommGroup T]
  [Module K T]

/-- **The equivariant maps of the weight `w` with the weights `κ` on the source**: the linear maps `f` from a
representation `σ` of `𝔤𝔩(M|L)` to a space `T` with operators `O x` for the matrix units `x`, such that
`f(E_x u) = O_x f(u)`, such that all values belong to the subspace `P`, and such that a basis vector `j` of the source
is mapped to an eigenvector of `E` with the eigenvalue `w + κ j`. -/
def srcWeightMaps (O : I × I → Module.End K T) (E : Module.End K T) (P : Submodule K T) (σ : GlRep K p J')
    (κ : J' → ℤ) (w : ℤ) : Submodule K ((J' →₀ K) →ₗ[K] T) where
  carrier := {f | (∀ x u, f (σ.op x u) = O x (f u)) ∧ (∀ u, E (f u) = f (wtOp K κ u) + (w : K) • f u) ∧
    ∀ u, f u ∈ P}
  zero_mem' := ⟨fun x u => by simp, fun u => by simp, fun u => zero_mem P⟩
  add_mem' := by
    rintro f g ⟨h1, h2, h3⟩ ⟨h1', h2', h3'⟩
    refine ⟨fun x u => ?_, fun u => ?_, fun u => add_mem (h3 u) (h3' u)⟩
    · rw [LinearMap.add_apply, h1, h1', LinearMap.add_apply, map_add]
    · rw [LinearMap.add_apply, map_add, h2, h2', LinearMap.add_apply, smul_add]
      abel
  smul_mem' := by
    rintro c f ⟨h1, h2, h3⟩
    refine ⟨fun x u => ?_, fun u => ?_, fun u => P.smul_mem c (h3 u)⟩
    · rw [LinearMap.smul_apply, h1, LinearMap.smul_apply, map_smul]
    · rw [LinearMap.smul_apply, map_smul, h2, LinearMap.smul_apply, smul_add, smul_comm]

variable {O : I × I → Module.End K T} {E : Module.End K T} {P : Submodule K T} {σ : GlRep K p J'} {κ : J' → ℤ}
  {w : ℤ}

/-- **Constant weights on the source**: for `κ = c` the maps with the weights `κ` on the source and the weight `w` are
the equivariant maps of the weight `w + c`. -/
theorem srcWeightMaps_const (c : ℤ) : srcWeightMaps O E P σ (fun _ => c) w = weightMaps O E P σ (w + c) := by
  have h : ∀ u : J' →₀ K, wtOp K (fun _ => c) u = (c : K) • u := fun u => by
    ext j
    rw [wtOp_apply, Finsupp.smul_apply, smul_eq_mul]
  ext f
  change (_ ∧ (∀ u, E (f u) = f (wtOp K (fun _ => c) u) + (w : K) • f u) ∧ _) ↔
    (_ ∧ (∀ u, E (f u) = ((w + c : ℤ) : K) • f u) ∧ _)
  refine and_congr_right fun _ => and_congr_left fun _ => forall_congr' fun u => ?_
  rw [h, map_smul, Int.cast_add, add_smul, add_comm]

/-- With a larger subspace for the values there are more maps. -/
theorem srcWeightMaps_mono {P' : Submodule K T} (h : P ≤ P') : srcWeightMaps O E P σ κ w ≤ srcWeightMaps O E P' σ κ w :=
  fun _ hf => ⟨hf.1, hf.2.1, fun u => h (hf.2.2 u)⟩

/-- **Composition with a map of the target.** Let the linear map `g : T → T'` commute with the operators `O x` on `P`,
and let `g E = (E' + c) g` on `P` for a number `c`. If `f` is an equivariant map of the weight `w` with values in `P`,
then `g ∘ f` is an equivariant map of the weight `w - c` with the same weights on the source. -/
theorem comp_mem_srcWeightMaps {T' : Type*} [AddCommGroup T'] [Module K T'] {O' : I × I → Module.End K T'}
    {E' : Module.End K T'} {P' : Submodule K T'} {g : T →ₗ[K] T'} {c : ℤ} (hO : ∀ x, ∀ t ∈ P, g (O x t) = O' x (g t))
    (hE : ∀ t ∈ P, g (E t) = E' (g t) + (c : K) • g t) (hP : ∀ t ∈ P, g t ∈ P') {f : (J' →₀ K) →ₗ[K] T}
    (hf : f ∈ srcWeightMaps O E P σ κ w) : g ∘ₗ f ∈ srcWeightMaps O' E' P' σ κ (w - c) := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x u => ?_, fun u => ?_, fun u => hP _ (h3 u)⟩
  · rw [LinearMap.comp_apply, h1, hO x _ (h3 u), LinearMap.comp_apply]
  · simp only [LinearMap.comp_apply]
    rw [eq_sub_of_add_eq (hE _ (h3 u)).symm, h2, map_add, map_smul, Int.cast_sub, sub_smul]
    abel

/-- **Composition with a map of the source.** A linear map `h : σ' → σ` that commutes with the matrix units and maps the
weights `κ'` to the weights `κ` maps equivariant maps from `σ` to equivariant maps from `σ'`. -/
theorem comp_mem_srcWeightMaps' {J'' : Type*} {σ' : GlRep K p J''} {κ' : J'' → ℤ} {h : (J'' →₀ K) →ₗ[K] (J' →₀ K)}
    (hh : ∀ x u, h (σ'.op x u) = σ.op x (h u)) (hκ : ∀ u, h (wtOp K κ' u) = wtOp K κ (h u))
    {f : (J' →₀ K) →ₗ[K] T} (hf : f ∈ srcWeightMaps O E P σ κ w) : f ∘ₗ h ∈ srcWeightMaps O E P σ' κ' w := by
  obtain ⟨h1, h2, h3⟩ := hf
  refine ⟨fun x u => by rw [LinearMap.comp_apply, hh, h1, LinearMap.comp_apply], fun u => ?_, fun u => h3 (h u)⟩
  simp only [LinearMap.comp_apply]
  rw [h2, hκ]

end Def

/-! ### Bounds -/

section Bounds

variable {K T : Type*} [Field K] [AddCommMonoid T] [Module K T] {W : Submodule K T} {A B : Type*}

/-- **A bound by a larger set.** If the dimension of `W` is bounded by `A`, and `A` embeds into `B`, then it is bounded
by `B`. -/
theorem DimLE.of_embedding (h : DimLE W A) (e : A ↪ B) : DimLE W B := fun U hU hf =>
  (h U hU hf).map fun e' => e'.trans e

/-- **A bound by a finite set gives a finite dimension.** -/
theorem DimLE.finite [Finite A] (h : DimLE W A) : Module.Finite K W := by
  let := Module.addCommMonoidToAddCommGroup K (M := T)
  refine Module.rank_lt_aleph0_iff.mp ((rank_le (n := Nat.card A) fun s hs => ?_).trans_lt
    Cardinal.natCast_lt_aleph0)
  -- a linearly independent finite subset of `W` spans a subspace of `W` with as many dimensions as elements
  have h1 := hs.map' W.subtype (Submodule.ker_subtype W)
  have h2 : Submodule.span K (Set.range (W.subtype ∘ fun i : s => (i : W))) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (i : W).2)
  obtain ⟨e⟩ := h _ h2 (FiniteDimensional.span_of_finite K (Set.finite_range _))
  rw [finrank_span_eq_card h1, Fintype.card_coe] at e
  simpa using Finite.card_le_of_embedding e

/-- **The dimension is at most the number of the elements** of a finite set that bounds it. -/
theorem DimLE.finrank_le [Finite A] (h : DimLE W A) : Module.finrank K W ≤ Nat.card A := by
  have := h.finite
  obtain ⟨e⟩ := h W le_rfl inferInstance
  simpa using Finite.card_le_of_embedding e

/-- **A bound by the empty set**: the space is zero. -/
theorem DimLE.eq_bot [IsEmpty A] (h : DimLE W A) : W = ⊥ := by
  let := Module.addCommMonoidToAddCommGroup K (M := T)
  have := h.finite
  have h1 := h.finrank_le
  rw [Nat.card_of_isEmpty, Nat.le_zero] at h1
  exact Submodule.finrank_eq_zero.mp h1

end Bounds

section Steps

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [DecidableEq I] {n : ℕ} {p : I → Parity} {J J' : Type*}
  {δ : Fin n ⊕ (I ⊕ I) → ℤ → ℤ} {P : Set ((Fin n ⊕ (I ⊕ I)) × ℤ)} {τ : GlRep K p J} {k : J → ℤ} {σ : GlRep K p J'}
  {κ : J' → ℤ} {w : ℤ} {A : Type*}

/-- **A change of the modes of the letters**, with weights on the source. Let the change of the modes replace different
letters of `P` by different letters of `Q`, and let it preserve the weights of the letters. Then the equivariant maps
with letters in `P` are bounded by those with letters in `Q`. -/
theorem DimLE.of_srcLineShift {n' : ℕ} {ψ : Fin n → Fin n'} {φt : Fin n → ℤ → ℤ} {φx φy : ℤ → ℤ}
    {δ' : Fin n' ⊕ (I ⊕ I) → ℤ → ℤ} {Q : Set ((Fin n' ⊕ (I ⊕ I)) × ℤ)} (hP : ∀ x ∈ P, x.2 < 0)
    (hφ : ∀ x ∈ P, lineMode φt φx φy x.1 x.2 < 0)
    (hi : Set.InjOn (fun x : (Fin n ⊕ (I ⊕ I)) × ℤ => (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2)) P)
    (hδ : ∀ a m, m < 0 → lineMode φt φx φy a m < 0 → δ' (lineLetter ψ a) (lineMode φt φx φy a m) = δ a m)
    (hPQ : ∀ x ∈ P, (lineLetter ψ x.1, lineMode φt φx φy x.1 x.2) ∈ Q)
    (h : DimLE (srcWeightMaps (lineOp n' τ) (modeEnergy n' p δ' k) (tensorIn _ (letterSpan _ Q)) σ κ w) A) :
    DimLE (srcWeightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ κ w) A := by
  refine .of_map (LinearMap.compRight K (TensorProduct.map LinearMap.id (lineShift K p ψ φt φx φy)))
    (fun f hf => ?_) (fun _ hf h0 => eq_zero_of_lineShift hP hφ hi hf.2.2 h0) h
  have h1 := comp_mem_srcWeightMaps (c := 0) (O' := lineOp n' τ) (E' := modeEnergy n' p δ' k)
    (P' := tensorIn _ (letterSpan _ Q)) (fun x t _ => map_lineShift_lineOp ψ φt φx φy τ x t) (fun t _ => by
      rw [Int.cast_zero, zero_smul, add_zero]
      exact map_lineShift_modeEnergy hδ k t) (fun t ht => map_lineShift_mem hP (fun x hx _ => hPQ x hx) ht) hf
  rwa [sub_zero] at h1

/-- **An isomorphism of the first factor of the target**, with weights on the source. Let `g` be an isomorphism from the
representation `τ` to `τ'` that preserves the weights of the vectors. The equivariant maps to `τ ⊗ F` are bounded by
the equivariant maps to `τ' ⊗ F`. -/
theorem DimLE.of_srcTarget {J₁ : Type*} {τ' : GlRep K p J₁} {k' : J₁ → ℤ} (g : (J →₀ K) ≃ₗ[K] (J₁ →₀ K))
    (hg : τ.IsHom τ' g) (hk : ∀ u, g (wtOp K k u) = wtOp K k' (g u))
    (h : DimLE (srcWeightMaps (lineOp n τ') (modeEnergy n p δ k') (tensorIn _ (letterSpan _ P)) σ κ w) A) :
    DimLE (srcWeightMaps (lineOp n τ) (modeEnergy n p δ k) (tensorIn _ (letterSpan _ P)) σ κ w) A := by
  refine .of_map (LinearMap.compRight K (TensorProduct.map g.toLinearMap LinearMap.id)) (fun f hf => ?_)
    (fun f _ h0 => LinearMap.ext fun u => ?_) h
  · have h1 := comp_mem_srcWeightMaps (c := 0) (E' := modeEnergy n p δ k') (P' := tensorIn _ (letterSpan _ P))
      (fun x t _ => map_lineOp hg x t) (fun t _ => map_modeEnergy (fun u => by
        rw [Int.cast_zero, zero_smul, add_zero]; exact hk u) t) (fun t ht => map_mem_tensorIn _ (fun f hf => hf) ht) hf
    rwa [sub_zero] at h1
  · have h1 : ∀ y : (J →₀ K) ⊗[K] LineFree K n p, TensorProduct.map g.symm.toLinearMap LinearMap.id
        (TensorProduct.map g.toLinearMap LinearMap.id y) = y := fun y => by
      induction y using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul u f => simp
    have h2 : TensorProduct.map g.toLinearMap LinearMap.id (f u) = 0 := LinearMap.congr_fun h0 u
    rw [← h1 (f u), h2, map_zero]
    rfl

omit [Algebra ℚ K] in
/-- **An isomorphism of the source** that preserves the weights. Let `g` be an isomorphism from a representation `σ'`
with the weights `κ'` to `σ` with the weights `κ`. The equivariant maps from `σ` are bounded by the equivariant maps
from `σ'`. -/
theorem DimLE.of_srcSource {T : Type*} [AddCommGroup T] [Module K T] {O : I × I → Module.End K T}
    {E : Module.End K T} {S : Submodule K T} {J'' : Type*} {σ' : GlRep K p J''} {κ' : J'' → ℤ}
    (g : (J'' →₀ K) ≃ₗ[K] (J' →₀ K)) (hg : ∀ x u, g (σ'.op x u) = σ.op x (g u))
    (hκ : ∀ u, g (wtOp K κ' u) = wtOp K κ (g u)) (h : DimLE (srcWeightMaps O E S σ' κ' w) A) :
    DimLE (srcWeightMaps O E S σ κ w) A := by
  refine .of_map (LinearMap.lcomp K _ g.toLinearMap) (fun f hf => comp_mem_srcWeightMaps' hg hκ hf)
    (fun f _ hf => LinearMap.ext fun u => ?_) h
  have h1 : f (g (g.symm u)) = 0 := LinearMap.congr_fun hf (g.symm u)
  rwa [g.apply_symm_apply] at h1

end Steps

end W1Infinity.BRST

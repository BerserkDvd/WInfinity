module

public import W1Infinity.BRST.LineOperators.CornerPlanePartitions
public import W1Infinity.BRST.SpectralFlow.Modules.ShiftSums

import W1Infinity.Boxes.ShiftedModules

/-!
# The spectral shift for modules of `Y_{L,M,N}[Ψ]`

Let `Ψ` be irrational. The algebra `Y_{L,M,N}[Ψ]` (`brstCorner L M N Ψ`) contains the current `J` (`brstField` for
`i = 0`), the image of the current `J` of `W_{1+∞}`. Its zero mode vanishes on the algebra, and its positive modes are
locally nilpotent. So every module `U` of `Y_{L,M,N}[Ψ]` can be shifted by the current `cJ`, for every `c ∈ K`. The
shifted module (`brstShift hΨ L M N c U`) is the space `U` with the fields

    Y'(a, z) = Y(Δ(z)a, z),      Δ(z) = exp(c ∑_{n ≥ 1} ((-1)^{n+1}/n) J₍ₙ₎ z⁻ⁿ).

It is again a module of `Y_{L,M,N}[Ψ]`. For the modes of `J` and `T` this means `J'_n = J_n + cψ δ` and
`L'_n = L_n + c J_n + (c²ψ/2) δ`, where `δ = δ_{n,0}`, and `ψ = brstLevel L M N Ψ` is the level of `J`. So if `J₀` acts
as a number, then the eigenvalues of `L₀` are shifted by a constant. For the affine Yangian of `gl₁` it is the shift of
the spectral parameter: `e'(u) = e(u - c)`, `f'(u) = f(u - c)`, `ψ'(u) = ψ(u - c)`; see `SpectralShift`.

* `comap_brstShift`: as a module of `W_{1+∞}`, the module `brstShift hΨ L M N c U` is the module `U`, shifted by the
  current `cJ` of `W_{1+∞}` (`shiftModule`).
* `brstShift_brstShift`, `brstShift_zero`: the shift by `c` followed by the shift by `c'` is the shift by `c + c'`, and
  the shift by zero does not change the action.
* `exists_equiv_brstShift_neg`: if `U`, shifted by `cJ`, and `U'` are modules of plane partitions with the same legs,
  then `U` is isomorphic to `U'`, shifted by `-cJ`.

*Proof.* The homomorphism `brstHom` from `W_{1+∞}` to `Y_{L,M,N}[Ψ]` is surjective, and the shift is functorial
(`VertexModule.comap_shift`). So the statements follow from those for `W_{1+∞}`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity

open W1Infinity.VOA VertexSuperAlgebra W1Inf
open W1Infinity.Algebra hiding invFact

/-! ### Images of currents -/

section Image

variable {R V W : Type*} [CommRing R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexAlgebra R V] [AddCommGroup W]
  [Module R W] [VertexAlgebra R W] (f : VertexAlgHom R V W) {h : V} {κ : R}

/-- **The image of a current** under a homomorphism of vertex algebras is a current of the same level. -/
theorem IsCurrent.map (hh : IsCurrent (R := R) h κ) : IsCurrent (R := R) (f h) κ where
  zero := by rw [← f.map_prod, hh.zero, map_zero]
  one := by rw [← f.map_prod, hh.one, map_smul, f.map_vac]
  ge_two k hk := by rw [← f.map_prod, hh.ge_two k hk, map_zero]

/-- If all products of `N` positive modes of `h` annihilate `x`, then all products of `N` positive modes of `f(h)`
annihilate `f(x)`. -/
theorem IsNil.map {N : ℕ} {x : V} (hx : IsNil R h N x) : IsNil R (f h) N (f x) := by
  have h1 : ∀ (l : List ℕ) (y : V), annWord R (f h) l (f y) = f (annWord R h l y) := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons n l ih => intro y; rw [annWord_cons, annWord_cons, ← f.map_prod, ih]
  exact fun l hl => by rw [h1, hx l hl, map_zero]

/-- **The shift is functorial**, version for modules. Let `f` be a homomorphism of vertex algebras, let `h' = f(h)` be
the image of the current `h`, and let `M` be a module over the target of `f`. Suppose that the zero modes of `h` and
`h'` vanish on the two algebras and that their positive modes are locally nilpotent, so that both shifts are defined.
One can shift `M` by the current `h'` and then restrict the action along `f`, or one can first restrict the action and
then shift by `h`. The results agree. -/
theorem VertexModule.comap_shift {M : Type*} [AddCommGroup M] [Module R M] [VertexModule R W M]
    (hh : IsCurrent (R := R) h κ) (h0 : ∀ x : V, prod (𝕜 := R) 0 h x = 0) (hnil : ∀ x : V, ∃ N, IsNil R h N x)
    {h' : W} (hf : f h = h') {κ' : R} (hh' : IsCurrent (R := R) h' κ') (h0' : ∀ x : W, prod (𝕜 := R) 0 h' x = 0)
    (hnil' : ∀ x : W, ∃ N, IsNil R h' N x) :
    (letI := (VertexModule.shift hh' h0' hnil' : VertexModule R W M); VertexModule.comap (M := M) f) =
      (letI := VertexModule.comap (M := M) f; VertexModule.shift hh h0 hnil) := by
  subst hf
  -- a module structure is determined by the operators `a₍ₙ₎`
  have key : ∀ m m' : VertexModule R V M, m.act = m'.act → m = m' := by
    rintro ⟨⟩ ⟨⟩ rfl
    rfl
  refine key _ _ (funext fun n => LinearMap.ext fun x => LinearMap.ext fun v => finiteSum_congr fun k => ?_)
  exact congrArg (fun y => VertexModule.act (R := R) (n - k) y v)
    (ModuleShift.map_shiftCoeff f hh h0 hh' h0' k x).symm

end Image

end W1Infinity

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra W1Inf Hook

universe u

variable {K : Type u} [Field K] [Algebra ℚ K] {Ψ : K} (hΨ : ∀ r : ℚ, algebraMap ℚ K r ≠ Ψ) (L M N : ℕ)

/-! ### The current of `Y_{L,M,N}[Ψ]` -/

/-- The field `J` of `Y_{L,M,N}[Ψ]` is a current of the level `brstLevel L M N Ψ`. -/
theorem isCurrent_brstField_zero : IsCurrent (R := K)
    (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) (brstLevel L M N Ψ) :=
  brstHom_lowSpin hΨ L M N 0 ▸ (isCurrent_J 1 (-Ψ) (brstLevel L M N Ψ)).map (brstHom hΨ L M N)

/-- The zero mode of the field `J` of `Y_{L,M,N}[Ψ]` vanishes on `Y_{L,M,N}[Ψ]`. -/
theorem prod_zero_brstField_zero (x : (brstCorner L M N Ψ).carrier) :
    prod (𝕜 := K) 0 (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) x = 0 := by
  obtain ⟨a, rfl⟩ := brstHom_surjective hΨ L M N x
  refine (congrArg (fun y => prod (𝕜 := K) 0 y (brstHom hΨ L M N a)) (brstHom_lowSpin hΨ L M N 0)).symm.trans ?_
  refine ((brstHom hΨ L M N).map_prod 0 _ a).symm.trans ?_
  exact (congrArg (brstHom hΨ L M N) (current_zero 1 (-Ψ) _ a)).trans (map_zero _)

/-- The positive modes of the field `J` are locally nilpotent on `Y_{L,M,N}[Ψ]`. -/
theorem exists_isNil_brstField_zero (x : (brstCorner L M N Ψ).carrier) :
    ∃ n, IsNil K (brstField L M N (ne_zero_of_irrational hΨ) (ne_one_of_irrational hΨ) 0) n x := by
  obtain ⟨a, rfl⟩ := brstHom_surjective hΨ L M N x
  obtain ⟨n, hn⟩ := exists_isNil 1 (-Ψ) a
  exact ⟨n, brstHom_lowSpin hΨ L M N 0 ▸ hn.map (brstHom hΨ L M N)⟩

/-! ### The shifted module -/

section Shift

variable (c : K) (U : Type*) [AddCommGroup U] [Module K U] [VertexModule K (brstCorner L M N Ψ).carrier U]

/-- **The spectral shift of a module of `Y_{L,M,N}[Ψ]`**, for irrational `Ψ`: the module `U`, shifted by the current
`cJ`. It is the space `U` with the fields `Y'(a, z) = Y(Δ(z)a, z)`, where
`Δ(z) = exp(c ∑_{n ≥ 1} ((-1)^{n+1}/n) J₍ₙ₎ z⁻ⁿ)`; see `VertexModule.shift`. For the affine Yangian of `gl₁` this is the
shift `u ↦ u - c` of the spectral parameter. In a statement on the shifted module we write
`letI := brstShift hΨ L M N c U`. Then the given action of `Y_{L,M,N}[Ψ]` on `U` is replaced by the shifted one. -/
@[reducible] def brstShift : VertexModule K (brstCorner L M N Ψ).carrier U :=
  VertexModule.shift (ModuleShift.isCurrent_smul c (isCurrent_brstField_zero hΨ L M N))
    (ModuleShift.prod_zero_smul c (prod_zero_brstField_zero hΨ L M N))
    (ModuleShift.exists_isNil_smul c (exists_isNil_brstField_zero hΨ L M N))

/-- **The shift for `Y_{L,M,N}[Ψ]` and the shift for `W_{1+∞}` agree**: the algebra `W_{1+∞}` acts on the shifted module
`brstShift hΨ L M N c U` through `brstHom` by the action on `U`, shifted by the current `cJ` of `W_{1+∞}`. -/
theorem comap_brstShift : (letI := brstShift hΨ L M N c U; VertexModule.comap (M := U) (brstHom hΨ L M N)) =
    (letI := VertexModule.comap (M := U) (brstHom hΨ L M N); shiftModule 1 (-Ψ) (brstLevel L M N Ψ) U c) := by
  refine VertexModule.comap_shift _ _ _ _ ((map_smul _ _ _).trans ?_) _ _ _
  exact congrArg (c • ·) (brstHom_lowSpin hΨ L M N 0)

variable {L M N}

/-- **The shift by zero** does not change the action. -/
theorem brstShift_zero (n : ℤ) (x : (brstCorner L M N Ψ).carrier) (v : U) :
    (brstShift hΨ L M N 0 U).act n x v = VertexModule.act (R := K) n x v := by
  obtain ⟨a, rfl⟩ := brstHom_surjective hΨ L M N x
  have h := congrArg (fun S : VertexModule K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) U => S.act n a v)
    (comap_brstShift hΨ L M N 0 U)
  exact h.trans (letI := VertexModule.comap (M := U) (brstHom hΨ L M N); shiftModule_zero n a v)

/-- **Shifts can be added**: the shift by `c`, followed by the shift by `c'`, is the shift by `c + c'`. -/
theorem brstShift_brstShift (c' : K) (n : ℤ) (x : (brstCorner L M N Ψ).carrier) (v : U) :
    (letI := brstShift hΨ L M N c U; brstShift hΨ L M N c' U).act n x v =
      (brstShift hΨ L M N (c + c') U).act n x v := by
  obtain ⟨a, rfl⟩ := brstHom_surjective hΨ L M N x
  have h1 := letI := brstShift hΨ L M N c U
    congrArg (fun S : VertexModule K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) U => S.act n a v)
      (comap_brstShift hΨ L M N c' U)
  have h2 := congrArg (fun S : VertexModule K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) U => S.act n a v)
    (comap_brstShift hΨ L M N (c + c') U)
  refine h1.trans (Eq.trans ?_ h2.symm)
  refine (congrArg (fun S : VertexModule K (W1Inf K 1 (-Ψ) (brstLevel L M N Ψ)) U =>
    (letI := S; shiftModule 1 (-Ψ) (brstLevel L M N Ψ) U c').act n a v) (comap_brstShift hΨ L M N c U)).trans ?_
  exact letI := VertexModule.comap (M := U) (brstHom hΨ L M N); shiftModule_shiftModule c c' n a v

end Shift

/-! ### Modules of plane partitions -/

section PlanePartitions

variable {L M N} {Λ : Fin 3 → YoungDiagram} {c : K} {U U' : Type*} [AddCommGroup U] [Module K U]
  [VertexModule K (brstCorner L M N Ψ).carrier U] [AddCommGroup U'] [Module K U']
  [VertexModule K (brstCorner L M N Ψ).carrier U']

/-- **Moving a shift to the other side.** If the module `U` of `Y_{L,M,N}[Ψ]`, shifted by the current `cJ`, and the
module `U'` are modules of plane partitions with the same legs, then `U` is isomorphic to the module `U'`, shifted by
the current `-cJ`. -/
theorem exists_equiv_brstShift_neg
    (hU : letI := brstShift hΨ L M N c U; IsCornerPlanePartitionModule hΨ L M N Λ U)
    (hU' : IsCornerPlanePartitionModule hΨ L M N Λ U') :
    letI := brstShift hΨ L M N (-c) U'
    ∃ e : U ≃ₗ[K] U', VertexModule.IsHom K (brstCorner L M N Ψ).carrier e.toLinearMap := by
  obtain ⟨e, he⟩ := letI := brstShift hΨ L M N c U; hU.exists_linearEquiv hU'
  refine ⟨e, fun n x v => ?_⟩
  have h1 := letI := brstShift hΨ L M N c U
    he.shift (ModuleShift.isCurrent_smul (-c) (isCurrent_brstField_zero hΨ L M N))
      (ModuleShift.prod_zero_smul (-c) (prod_zero_brstField_zero hΨ L M N))
      (ModuleShift.exists_isNil_smul (-c) (exists_isNil_brstField_zero hΨ L M N)) n x v
  refine Eq.trans (congrArg e ?_) h1
  refine Eq.trans ?_ (brstShift_brstShift hΨ c U (-c) n x v).symm
  rw [add_neg_cancel]
  exact (brstShift_zero hΨ U n x v).symm

end PlanePartitions

end W1Infinity.BRST

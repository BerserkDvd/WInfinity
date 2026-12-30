module

public import RectangularW.Miura.Vacuum
public import RectangularW.Points

/-!
# The vacuum expectation value of `W_{1+∞}` with matrix coefficients

`MatW1Inf.vacExp I ε₁ ε₃ c` is the vacuum expectation value: the coefficient of the vacuum in the basis of ordered
words. It is the only functional that is one on the vacuum and vanishes on the image of the creation modes of the
generators (`MatW1Inf.vacExp_gen`, `MatW1Inf.vacExp_unique`). It vanishes on the vectors of every weight `d ≠ 0`, see
`RectangularW.VacuumWeights`.

*Proof.* It is enough to check the vanishing over the polynomial ring `ℚ[ε₁, ε₃, c]` at the points `c = L/ε₁`. There
the generators are mapped to the coefficients of the Miura operator with `L` factors, and the vacuum expectation
values agree (`MatW1Inf.copiesVacExp_pointHom`).
-/

@[expose] public section

noncomputable section

namespace RectangularW

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {R : Type*} [CommRing R] [Algebra ℚ R]

section Functional

variable {ε₁ ε₃ c : R}

variable (I ε₁ ε₃ c) in
/-- **The vacuum expectation value** on `W_{1+∞}` with matrix coefficients: the coefficient of the vacuum in the basis
of ordered words. See `vacExp_unique` for a description without a basis. -/
def vacExp : MatW1Inf I R ε₁ ε₃ c →ₗ[R] R := (Finsupp.lapply 0).comp coeffLinear.toLinearMap

/-- The vacuum expectation value of a vector is its coefficient at the empty word. -/
theorem vacExp_apply (x : MatW1Inf I R ε₁ ε₃ c) : vacExp I ε₁ ε₃ c x = x.coeff 0 := rfl

/-- The empty word has the vacuum expectation value one. -/
theorem vacExp_basis_zero : vacExp I ε₁ ε₃ c (basis 0) = 1 := Finsupp.single_eq_same

/-- The vacuum expectation values of the other basis vectors vanish. -/
theorem vacExp_basis {m : MatMonomial I} (hm : m ≠ 0) : vacExp I ε₁ ε₃ c (basis m) = 0 :=
  Finsupp.single_eq_of_ne hm.symm

variable [DecidableEq I] [Fintype I]

/-- The homomorphism to the point `c = L/ε₁` preserves the vacuum expectation value. -/
theorem copiesVacExp_pointHom (L : ℕ) (x : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c) :
    copiesVacExp _ (pointHom I L x) = genPt L (vacExp I _ _ _ x) := by
  let f : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₛₗ[genPt L] GenRing :=
    (copiesVacExp (GenRing.eps₃ * GenRing.inv)).comp (pointHom I L)
  let g : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c →ₛₗ[genPt L] GenRing :=
    { toFun := fun x => genPt L (vacExp I _ _ _ x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, smul_eq_mul, map_mul, smul_eq_mul] }
  have h : f = g := basis.ext fun m => by
    change copiesVacExp _ (pointHom I L (basis m)) = genPt L (vacExp I _ _ _ (basis m))
    rw [pointHom_basis, scaledWord]
    by_cases hm : m = 0
    · rw [hm, vacExp_basis_zero, map_one, ordered, Multiset.toList_zero, modeWord_nil, copiesVacExp_vac]
    · -- a word with at least one letter begins with a creation mode of a coefficient of the Miura operator
      obtain ⟨p, l, hl⟩ := List.exists_cons_of_ne_nil fun h0 : ordered m = [] => hm (by
        rw [← coe_ordered m, h0]; rfl)
      rw [vacExp_basis hm, map_zero, hl, modeWord_cons, map_smul, LinearMap.smul_apply, map_smul, miuraGen,
        copiesVacExp_miura _ _ (by omega), smul_zero]
  exact LinearMap.congr_fun h x

variable [Nontrivial I]

/-- The vacuum expectation value of the vacuum is one. -/
theorem vacExp_vac : vacExp I ε₁ ε₃ c (vac (𝕜 := R)) = 1 := by rw [vac_eq_basis, vacExp_basis_zero]

/-- The vacuum expectation value vanishes on the image of the creation modes of the generators. -/
theorem vacExp_gen (s : ℕ) (a b : I) (r : ℕ) (x : MatW1Inf I R ε₁ ε₃ c) :
    vacExp I ε₁ ε₃ c (prod (𝕜 := R) (-1 - (r : ℤ)) (gen ε₁ ε₃ c s a b) x) = 0 := by
  -- over the polynomial ring this can be checked at the points `c = L/ε₁`
  have h0 : ∀ y : MatW1Inf I MatPar MatPar.e₁ MatPar.e₃ MatPar.c,
      vacExp I _ _ _ (prod (𝕜 := MatPar) (-1 - (r : ℤ)) (gen _ _ _ s a b) y) = 0 := fun y =>
    eq_zero_of_genPt 0 fun L _ => by
      rw [← copiesVacExp_pointHom, (pointHom_isVertexHom L).map_prod, pointHom_gen, normMiura, map_smul,
        LinearMap.smul_apply, map_smul, copiesVacExp_miura _ _ (by omega), smul_zero]
  have hf := map_isVertexHom (I := I) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c)
  have hx : x ∈ Submodule.span R (Set.range (map (I := I) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c)
    (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c))) := span_range_map (matParHom ε₁ ε₃ c) _ _ _ ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    rw [← map_gen (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c),
      ← hf.map_prod]
    exact (congrArg (matParHom ε₁ ε₃ c) (h0 y)).trans (map_zero _)
  | zero => rw [map_zero, map_zero]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
  | smul t x _ hx => rw [map_smul, map_smul, hx, smul_zero]

/-- The vacuum expectation value is the only functional with these two properties. -/
theorem vacExp_unique {ε : MatW1Inf I R ε₁ ε₃ c →ₗ[R] R} (h1 : ε (vac (𝕜 := R)) = 1)
    (h2 : ∀ (s : ℕ) (a b : I) (r : ℕ) (x : MatW1Inf I R ε₁ ε₃ c),
      ε (prod (𝕜 := R) (-1 - (r : ℤ)) (gen ε₁ ε₃ c s a b) x) = 0) : ε = vacExp I ε₁ ε₃ c :=
  basis.ext fun m => by
    by_cases hm : m = 0
    · rw [hm, ← vac_eq_basis, h1, vacExp_vac]
    · obtain ⟨p, l, hl⟩ := List.exists_cons_of_ne_nil fun h0 : ordered m = [] => hm (by
        rw [← coe_ordered m, h0]; rfl)
      rw [vacExp_basis hm, basis_eq_modeWord, hl, modeWord_cons]
      exact h2 _ _ _ _ _

end Functional

end MatW1Inf

end RectangularW

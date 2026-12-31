module

public import RectangularW.Super.Miura.Vacuum
public import RectangularW.Super.Points

/-!
# The vacuum expectation value of `W_{1+∞}` with matrix coefficients for even and odd indices

Let `p` be the parities of the matrix indices. `MatW1Inf.vacExp p ε₁ ε₃ c` is the vacuum expectation value: the
coefficient of the vacuum in the basis of ordered words without repeated odd letters. It is the only functional that is
one on the vacuum and vanishes on the image of the creation modes of the generators (`MatW1Inf.vacExp_gen`,
`MatW1Inf.vacExp_unique`). It vanishes on the odd vectors (`MatW1Inf.vacExp_odd`). It also vanishes on the vectors of
nonzero weight, see `RectangularW.Super.VacuumWeights`.

The formulas contain no signs, and the proof is the one for even indices (`RectangularW.Vacuum`). At the points
`c = L/ε₁` the generators are mapped to the coefficients of the Miura operator with `L` factors, and the vacuum
expectation values agree (`MatW1Inf.copiesVacExp_pointHom`). There the vanishing is `copiesVacExp_miura`.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Super

open VertexAlgebraTools VertexSuperAlgebra

namespace MatW1Inf

variable {I : Type*} {p : I → Parity} {R : Type*} [CommRing R] [Algebra ℚ R] {ε₁ ε₃ c : R}

variable (p ε₁ ε₃ c) in
/-- **The vacuum expectation value** on `W_{1+∞}` with matrix coefficients: the coefficient of the vacuum in the basis
of ordered words. See `vacExp_unique` for a description without a basis. -/
def vacExp : MatW1Inf p R ε₁ ε₃ c →ₗ[R] R := (Finsupp.lapply .empty).comp coeffLinear.toLinearMap

/-- The vacuum expectation value of a vector is its coefficient at the empty word. -/
theorem vacExp_apply (x : MatW1Inf p R ε₁ ε₃ c) : vacExp p ε₁ ε₃ c x = x.coeff .empty := rfl

/-- The empty word has the vacuum expectation value one. -/
theorem vacExp_basis_empty : vacExp p ε₁ ε₃ c (basis .empty) = 1 := Finsupp.single_eq_same

/-- The vacuum expectation values of the other basis vectors vanish. -/
theorem vacExp_basis {m : MatMonomial p} (hm : m ≠ .empty) : vacExp p ε₁ ε₃ c (basis m) = 0 :=
  Finsupp.single_eq_of_ne hm.symm

/-- The ordered word of a monomial with at least one letter has a first letter. -/
private theorem exists_ordered_eq_cons {m : MatMonomial p} (hm : m ≠ .empty) : ∃ x l, ordered m.1 = x :: l :=
  List.exists_cons_of_ne_nil fun h => hm (Subtype.ext (by rw [← coe_ordered m.1, h]; rfl))

variable [DecidableEq I] [Fintype I]

/-- The homomorphism to the point `c = L/ε₁` preserves the vacuum expectation value. -/
theorem copiesVacExp_pointHom (L : ℕ) (x : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c) :
    copiesVacExp p _ (pointHom p L x) = genPt L (vacExp p _ _ _ x) := by
  refine LinearMap.congr_fun (f := (copiesVacExp p (GenRing.eps₃ * GenRing.inv)).comp (pointHom p L))
    (g := (genPt L).toSemilinearMap.comp (vacExp p _ _ _)) (basis.ext fun m => ?_) x
  change copiesVacExp p _ (pointHom p L (basis m)) = genPt L (vacExp p _ _ _ (basis m))
  rw [pointHom_basis, scaledWord]
  by_cases hm : m = .empty
  · rw [hm, vacExp_basis_empty, map_one, MatMonomial.empty, ordered, Multiset.toList_zero, modeWord_nil,
      copiesVacExp_vac]
  · -- a word with at least one letter begins with a creation mode of a coefficient of the Miura operator
    obtain ⟨y, l, hl⟩ := exists_ordered_eq_cons hm
    rw [vacExp_basis hm, map_zero, hl, modeWord_cons, map_smul, LinearMap.smul_apply, map_smul, miuraGen,
      copiesVacExp_miura _ _ _ (by omega), smul_zero]

variable [Nontrivial I]

/-- The vacuum expectation value of the vacuum is one. -/
theorem vacExp_vac : vacExp p ε₁ ε₃ c (vac (𝕜 := R)) = 1 := by rw [vac_eq_basis, vacExp_basis_empty]

/-- The vacuum expectation value vanishes on the image of the creation modes of the generators. -/
theorem vacExp_gen (s : ℕ) (a b : I) (r : ℕ) (x : MatW1Inf p R ε₁ ε₃ c) :
    vacExp p ε₁ ε₃ c (prod (𝕜 := R) (-1 - (r : ℤ)) (gen p ε₁ ε₃ c s a b) x) = 0 := by
  -- over the polynomial ring this can be checked at the points `c = L/ε₁`
  have h0 : ∀ y : MatW1Inf p MatPar MatPar.e₁ MatPar.e₃ MatPar.c,
      vacExp p _ _ _ (prod (𝕜 := MatPar) (-1 - (r : ℤ)) (gen p _ _ _ s a b) y) = 0 := fun y =>
    eq_zero_of_genPt 0 fun L _ => by
      rw [← copiesVacExp_pointHom, (pointHom_isVertexHom L).map_prod, pointHom_gen, normMiura, map_smul,
        LinearMap.smul_apply, map_smul, copiesVacExp_miura _ _ _ (by omega), smul_zero]
  have hf := map_isVertexHom (p := p) (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c)
  refine LinearMap.congr_fun (f := (vacExp p ε₁ ε₃ c).comp (prod (𝕜 := R) (-1 - (r : ℤ)) (gen p ε₁ ε₃ c s a b)))
    (g := 0) (LinearMap.ext_on_range (span_range_map (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c)
      (matParHom_e₃ ε₁ ε₃ c) (matParHom_c ε₁ ε₃ c)) fun y => ?_) x
  rw [LinearMap.comp_apply, ← map_gen (matParHom ε₁ ε₃ c) (matParHom_e₁ ε₁ ε₃ c) (matParHom_e₃ ε₁ ε₃ c)
    (matParHom_c ε₁ ε₃ c), ← hf.map_prod]
  exact (congrArg (matParHom ε₁ ε₃ c) (h0 y)).trans (map_zero _)

/-- The vacuum expectation value is the only functional with these two properties. -/
theorem vacExp_unique {ε : MatW1Inf p R ε₁ ε₃ c →ₗ[R] R} (h1 : ε (vac (𝕜 := R)) = 1)
    (h2 : ∀ (s : ℕ) (a b : I) (r : ℕ) (x : MatW1Inf p R ε₁ ε₃ c),
      ε (prod (𝕜 := R) (-1 - (r : ℤ)) (gen p ε₁ ε₃ c s a b) x) = 0) : ε = vacExp p ε₁ ε₃ c :=
  basis.ext fun m => by
    by_cases hm : m = .empty
    · rw [hm, ← vac_eq_basis, h1, vacExp_vac]
    · obtain ⟨y, l, hl⟩ := exists_ordered_eq_cons hm
      rw [vacExp_basis hm, basis_eq_modeWord, hl, modeWord_cons]
      exact h2 _ _ _ _ _

/-- The vacuum expectation value of an odd vector is zero. -/
theorem vacExp_odd (x : MatW1Inf p R ε₁ ε₃ c) : vacExp p ε₁ ε₃ c (proj (𝕜 := R) Parity.odd x) = 0 := by
  have h : monParity (.empty : MatMonomial p) = .even := by
    rw [monParity, MatMonomial.empty, ordered, Multiset.toList_zero, wordParity]
  rw [vacExp_apply, coeff_proj, h, ite_eq_right (by decide)]

instance : IsEvenFunctional (vacExp p ε₁ ε₃ c) := ⟨vacExp_odd⟩

end MatW1Inf

end RectangularW.Super

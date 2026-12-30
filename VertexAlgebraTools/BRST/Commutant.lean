module

public import VertexAlgebraTools.BRST.Coefficients

/-!
# The cohomology is the commutant

Let `i : A → W` be the matter algebra with its currents in the vertex superalgebra of the BRST complex
(`MatterEmbedding`), and let `Y` be the inverse of the form `κ₁ - κ₂`. Let `L` be the Sugawara operator of the currents
on `A`, and `L₁` the same operator on `W`. Assume

* that `L` is locally finite, that is, every vector of `A` is killed by a nonzero polynomial in `L`, and
* that `L₁` has none of the eigenvalues `-1/2, -1, -3/2, …`. (If `W` is the complex `A ⊗ U ⊗ ghosts`, then it is
  enough to know this for `L`.)

Then, for every set `J` of basis elements of `𝔤`,

* `toCohomology_bijective`: the homomorphism `v ↦ [i v]` from the commutant of the currents to the cohomology relative
  to `J` in the ghost number zero is bijective;
* `inclusionH_bijective`: so in the ghost number zero the natural homomorphisms between the cohomologies relative to
  different sets are isomorphisms;
* `subsingleton_H_neg`: the cohomology relative to `J` vanishes in the negative ghost numbers;
* `subsingleton_H`: the cohomology relative to all zero modes vanishes in all ghost numbers except zero.

*Proof.* This is a special case of the theorem on the cohomology with coefficients in
`VertexAlgebraTools.BRST.Coefficients`. The complex `N` is the whole space `W`, and the subspace `B` is the image of
`i` (`coefficients`). All modes `X₂_a₍ₙ₎`, `n ≥ 0`, of the auxiliary currents annihilate the vectors `i v`, so their
Sugawara operator is `h = 0` on `B`, and the invariants are the vectors `i v` with `v` in the commutant (`Q_i`).

*Sources.* For Lie algebras this BRST form of a coset is due to D. Karabali and H. J. Schnitzer, Nucl. Phys. B 329
(1990) 649, and S. Hwang and H. Rhedin, arXiv:hep-th/9305174, §3. For sums of Weyl modules of reductive Lie algebras and
of `osp(1|2m)` at irrational level it follows from T. Creutzig, A. R. Linshaw, S. Nakatsuka and R. Sato,
arXiv:2203.01843, Theorem 3.3.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.MatterEmbedding

open VertexSuperAlgebra LinearOPE

variable {I 𝕜 A W : Type*} [Fintype I] [DecidableEq I] [Field 𝕜] [Algebra ℚ 𝕜] [AddCommGroup A] [Module 𝕜 A]
  [VertexSuperAlgebra 𝕜 A] [AddCommGroup W] [Module 𝕜 W] [VertexSuperAlgebra 𝕜 W] {g : SuperLie I 𝕜}
    {κ₁ κ₂ : InvariantForm g}
  {S : BRSTData κ₁ κ₂ W} {X : AffineCurrents κ₁ A} (R : MatterEmbedding S X) (Y : InverseForm (κ₁.sub κ₂))

/-- **The whole complex as coefficients**: `N = W` and `B` is the image of the matter algebra. -/
def coefficients : BRSTCoefficients S Y where
  N := ⊤
  B := LinearMap.range R.i.toLinearMap
  h := 0
  B_le := le_top
  X₁_mem _ _ _ _ := Submodule.mem_top
  X₂_mem _ _ _ _ := Submodule.mem_top
  b_mem _ _ _ _ := Submodule.mem_top
  c_mem _ _ _ _ := Submodule.mem_top
  X₁_B a n := by
    rintro _ ⟨v, rfl⟩
    exact ⟨prod (𝕜 := 𝕜) n (X.X a) v, (R.i.map_prod n (X.X a) v).trans (by rw [R.X_eq]; rfl)⟩
  b_B a n := by rintro _ ⟨v, rfl⟩; exact R.b_i v a n
  c_B a n := by rintro _ ⟨v, rfl⟩; exact R.c_i v a n
  X₂_B a n _ := by rintro _ ⟨v, rfl⟩; exact R.x_i v a n
  L₂_B := by rintro _ ⟨v, rfl⟩; exact (S.X₂.L_eq_zero Y.neg (R.x_i v)).trans (zero_smul _ _).symm
  gen U hU h₁ h₂ h₃ := (R.gen U (fun v => hU ⟨v, rfl⟩) h₁ h₂ h₃).ge

/-- The cocycles of the whole complex. -/
private theorem mem_cocycles {J : Set I} {n : ℤ} {x : W} (hx : x ∈ S.matter.cocycles J n) :
    x ∈ (R.coefficients Y).cocycles J n := ⟨Submodule.mem_top, hx⟩

/-- For `v` in the commutant the vector `i v` is an invariant. -/
private theorem i_mem_inv {v : A} (hv : v ∈ (commutant 𝕜 X.par).carrier) : R.i v ∈ (R.coefficients Y).inv :=
  (R.coefficients Y).mem_inv_iff.mpr ⟨⟨v, rfl⟩, R.Q_i.mpr hv⟩

variable (hfin : ∀ v : A, ∃ p : Polynomial 𝕜, p ≠ 0 ∧ Polynomial.aeval (X.L Y) p v = 0)

include hfin in
/-- If the Sugawara operator is locally finite on `A`, then it is locally finite on the image of `A`. -/
private theorem B_le_locFin : (R.coefficients Y).B ≤ locallyFinitePart (S.X₁.L Y) := by
  rintro _ ⟨v, rfl⟩
  have h : S.X₁.Ω Y = R.i (X.Ω Y) := by simp only [AffineCurrents.Ω, R.X_eq, map_sum, map_smul, VertexAlgHom.map_prod]
  obtain ⟨p, hp, hv⟩ := hfin v
  refine ⟨p, hp, (aeval_intertwine (E := S.X₁.L Y) (J := X.L Y) (i := R.i.toLinearMap) (fun v => ?_) p v).trans ?_⟩
  · rw [AffineCurrents.L, h]; exact (R.i.map_prod 1 _ v).symm
  · rw [hv, map_zero]

/-! ### The theorems -/

variable (hneg : ∀ m : ℕ, 1 ≤ m → ∀ x : W, (2 : 𝕜) • S.X₁.L Y x + (m : 𝕜) • x = 0 → x = 0)

include hneg in
/-- The condition on the eigenvalues, for the whole complex. -/
private theorem neg_coefficients (m : ℕ) (hm : 1 ≤ m) (x : W) (_ : x ∈ (R.coefficients Y).N)
    (hx : (2 : 𝕜) • S.X₁.L Y x + ((m : 𝕜) + 2 * (R.coefficients Y).h) • x = 0) : x = 0 :=
  hneg m hm x (by rwa [show (R.coefficients Y).h = 0 from rfl, mul_zero, add_zero] at hx)

include R Y hfin hneg

/-- **The cohomology vanishes in the negative ghost numbers**, relative to every set of zero modes. -/
theorem subsingleton_H_neg (J : Set I) {n : ℤ} (hn : n < 0) : Subsingleton (S.matter.H J n) :=
  S.matter.subsingleton_H J fun _ hx => S.matter.coeffCoboundaries_le _ J n
    ((R.coefficients Y).cocycles_le_coboundaries_of_neg R.positive (R.B_le_locFin Y hfin) (R.neg_coefficients Y hneg)
      J hn (R.mem_cocycles Y hx))

/-- **The cohomology relative to all zero modes vanishes in all ghost numbers except zero.** -/
theorem subsingleton_H {n : ℤ} (hn : n ≠ 0) : Subsingleton (S.matter.H Set.univ n) :=
  S.matter.subsingleton_H _ fun _ hx => S.matter.coeffCoboundaries_le _ _ n
    ((R.coefficients Y).cocycles_le_coboundaries R.positive (R.B_le_locFin Y hfin) (R.neg_coefficients Y hneg) hn
      (R.mem_cocycles Y hx))

/-- **The cohomology in the ghost number zero is the commutant.** The homomorphism `v ↦ [i v]` from the commutant of the
currents to the cohomology relative to `J` in the ghost number zero is bijective, for every set `J`. -/
theorem toCohomology_bijective (J : Set I) : Function.Bijective (R.toCohomology J) := by
  constructor
  · refine (injective_iff_map_eq_zero _).mpr fun v hv => Subtype.ext (R.inj ?_)
    rw [R.toCohomology_apply, S.matter.cohomologyClass_eq_zero] at hv
    obtain ⟨y, h1, h2, h3⟩ := S.matter.mem_coboundaries.mp hv
    exact ((R.coefficients Y).eq_zero_of_mem_coboundaries R.positive (R.B_le_locFin Y hfin) (R.neg_coefficients Y hneg)
      (R.i_mem_inv Y v.2) (S.matter.mem_coeffCoboundaries.mpr ⟨y, Submodule.mem_top, h1, h2, h3⟩)).trans
        (map_zero R.i).symm
  · intro c
    obtain ⟨x, rfl⟩ := S.matter.cohomologyClass_surjective J c
    obtain ⟨_, hv, hb⟩ := (R.coefficients Y).exists_inv_sub_mem_coboundaries R.positive (R.B_le_locFin Y hfin)
      (R.neg_coefficients Y hneg) (R.mem_cocycles Y x.2)
    obtain ⟨⟨v, rfl⟩, hQ⟩ := (R.coefficients Y).mem_inv_iff.mp hv
    refine ⟨⟨v, R.Q_i.mp hQ⟩, ?_⟩
    rw [R.toCohomology_apply, eq_comm, ← sub_eq_zero, ← map_sub, S.matter.cohomologyClass_eq_zero]
    exact S.matter.coeffCoboundaries_le _ J 0 hb

/-- **In the ghost number zero the cohomology does not depend on the treatment of the zero modes.** For `J ⊆ J'` the
natural homomorphism from the cohomology relative to `J'` to the cohomology relative to `J` is bijective. For example,
the cohomology relative to all zero modes is isomorphic to the absolute cohomology. -/
theorem inclusionH_bijective {J J' : Set I} (h : J ⊆ J') : Function.Bijective (S.matter.inclusionH h) :=
  -- it maps the class `[i v]` relative to `J'` to the class `[i v]` relative to `J`
  (Function.Bijective.of_comp_iff _ (R.toCohomology_bijective Y hfin hneg J')).mp
    (R.toCohomology_bijective Y hfin hneg J)

end VertexAlgebraTools.MatterEmbedding

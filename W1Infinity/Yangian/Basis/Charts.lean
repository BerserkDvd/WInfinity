module

public import W1Infinity.Yangian.Chart.RankOne
public import W1Infinity.Yangian.Shifted.Image

/-!
# The two maps from the algebra of M2 branes at rank one

The chart at zero sends the vertical generators to the nonnegative modes of the current.
The other is obtained by the sign flip of the affine Yangian. The formulas of
Gaiotto, Rapčák and Zhou, arXiv:2309.16929, (7.1), hold with central letter `-ψ₀`
(`chart_down`, `chart_up`, `chart_fixed`, `chart_pole`). The two images and this letter generate
the affine Yangian (`charts_generate`). The parameters can be any two elements of a commutative
`ℚ`-algebra. The proof uses the polynomial formula for the image of `t₂, ₂` and the description
of the shifted subalgebra by its generators.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.Yangian W1Infinity.Yangian.AffineYangian
  W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R] [Algebra ℚ R] (a b : R)

local notation "Y" => AffineYangian (sigma₂ a b) (sigma₃ a b)
local notation "g" => A.gen 1 a b
local notation "z" => psi (sigma₂ a b) (sigma₃ a b) 0
local notation "u" => m2Mode (sigma₂ a b) (sigma₃ a b)
local notation "ι" => AffineYangian.flip (sigma₂ a b) (sigma₃ a b)

omit [Algebra ℚ R] in
/-- The cubic parameter of the first chart is the product of the three roots. -/
theorem parameter : a * b * eps3 1 a b = sigma₃ a b := by
  simp [sigma₃, eps₃, eps3]

/-- The M2 relations in the scalar presentation at rank one. -/
theorem laws : RankOne.Laws a b (u) := by
  have h : M2Relations (RankOne.sigma2 a b) (RankOne.sigma3 a b) (u) := by
    rw [show RankOne.sigma2 a b = sigma₂ a b by simp [RankOne.sigma2, sigma₂, eps3, eps₃],
      show RankOne.sigma3 a b = sigma₃ a b from parameter a b]
    exact m2Relations _ _
  exact ⟨h.low, h.cubic⟩

/-- The first chart on the rank-one presentation with both scalar and matrix generators. -/
def origin : A 1 a b →ₐ[R] Y := A.lift _ (RankOne.full_of_laws (laws a b))

/-- The two charts, indexed by the two copies in the gluing presentation. -/
def chart : Bool → (A 1 a b →ₐ[R] Y)
  | false => origin a b
  | true => (ι).toAlgHom.comp (origin a b)

/-- The first chart map on a generator. -/
theorem origin_gen (i : Gen R 1) : origin a b (g i) = RankOne.expand b (u) i :=
  A.lift_gen _ (RankOne.full_of_laws (laws a b)) i

/-- On the first chart the scalar generators have the values of the M2 homomorphism. -/
theorem chart_plus (n m : ℕ) : chart a b false (g (none, n, m)) = u n m :=
  origin_gen a b _

/-- The sign flip gives the second chart on every scalar generator. -/
theorem chart_minus (n m : ℕ) : chart a b true (g (none, n, m)) = ι (u n m) :=
  congrArg (ι) (chart_plus a b n m)

/-- Both charts vanish on the label zero. -/
theorem chart_matrix (i : Bool) (X : Mat R 1) (h : X 0 0 = 0) (n m : ℕ) :
    chart a b i (g (some X, n, m)) = 0 := by
  cases i <;> simp [chart, origin_gen, RankOne.expand, h]

/-- The common origin of the two charts. -/
theorem chart_zero : chart a b true (g (none, 0, 0)) = chart a b false (g (none, 0, 0)) := by
  rw [chart_minus, chart_plus]
  change ι (psi _ _ 1) = psi _ _ 1
  simp

/-- Image of the first low generator. -/
theorem chart_first : chart a b false (g (none, 0, 1)) = -f (sigma₂ a b) (sigma₃ a b) 0 :=
  (chart_plus a b 0 1).trans vertical_one

/-- Image of the second low generator. -/
theorem chart_second : chart a b true (g (none, 0, 1)) = e (sigma₂ a b) (sigma₃ a b) 0 := by
  rw [chart_minus]
  change ι (vertical _ _ 1) = _
  simp [vertical_one]

/-- The gluing identity for the lowering generator. -/
theorem chart_down : chart a b true (g (none, 1, 2)) =
    -chart a b false (g (none, 1, 0)) - sigma₃ a b • (chart a b true (g (none, 0, 1)) * (-z)) := by
  rw [chart_minus, chart_plus, chart_second, m2Mode_one_two, m2Mode_one_zero]
  simp [psi_zero_comm]

/-- The gluing identity for the raising generator. -/
theorem chart_up : chart a b true (g (none, 1, 0)) =
    -chart a b false (g (none, 1, 2)) + sigma₃ a b • (chart a b false (g (none, 0, 1)) * (-z)) := by
  rw [chart_minus, chart_plus, chart_first, m2Mode_one_two, m2Mode_one_zero]
  simp [psi_zero_comm]

/-- Both charts agree on the fixed mode. -/
theorem chart_fixed : chart a b true (g (none, 2, 2)) = chart a b false (g (none, 2, 2)) := by
  rw [chart_minus, chart_plus, m2Mode_two_two]
  simp [show (-1 : R) ^ 3 = -1 by ring, show (-1 : R) ^ 4 = 1 by ring]

/-- The images of the elements `t_{0,1}` of the two copies have the commutator `-ψ₀`. -/
theorem chart_pole : ⁅chart a b true (g (none, 0, 1)), chart a b false (g (none, 0, 1))⁆ = -z := by
  rw [chart_second, chart_first, lie_neg, (relations _ _).ef]

/-- The image of the first copy, the image of `t_{0,1}` of the second copy and `ψ₀` generate the affine Yangian. -/
theorem charts_generate (S : Subalgebra R (Y)) (ho : (chart a b false).range ≤ S)
    (hp : chart a b true (g (none, 0, 1)) ∈ S) (hc : -z ∈ S) : S = ⊤ := by
  have hu (n m : ℕ) : u n m ∈ S := ho ⟨_, chart_plus a b n m⟩
  have h : shifted (sigma₂ a b) (sigma₃ a b) ≤ S := by
    apply shifted_le_of_range_le _ (neg_mem_iff.mp hc)
    exact range_le_iff.mpr ⟨hu 0, by rw [← m2Mode_two_zero]; exact hu 2 0⟩
  obtain ⟨_, hf, hψ⟩ := shifted_le_iff.mp h
  rw [chart_second] at hp
  apply top_unique
  rw [← adjoin_eq_top (sigma₂ a b) (sigma₃ a b), Algebra.adjoin_le_iff]
  rintro x (rfl | rfl | h)
  · exact hp
  · exact hf 0
  · exact (show x = psi (sigma₂ a b) (sigma₃ a b) 3 from h).symm ▸ hψ 3

private theorem scalar_laws : RankOne.Laws a b (M2.t (sigma₂ a b) (sigma₃ a b)) := by
  have h : M2Relations (RankOne.sigma2 a b) (RankOne.sigma3 a b) (M2.t (sigma₂ a b) (sigma₃ a b)) := by
    rw [show RankOne.sigma2 a b = sigma₂ a b by simp [RankOne.sigma2, sigma₂, eps3, eps₃],
      show RankOne.sigma3 a b = sigma₃ a b from parameter a b]
    exact M2.relations _ _
  exact ⟨h.low, h.cubic⟩

/-- The scalar presentation is a quotient of the presentation with matrix generators. -/
theorem scalar_quotient :
    ∃ F : A 1 a b →ₐ[R] M2 (sigma₂ a b) (sigma₃ a b), Function.Surjective F ∧
      (m2ToYangian (sigma₂ a b) (sigma₃ a b)).comp F = origin a b ∧
      ∀ n m, F (g (none, n, m)) = M2.t (sigma₂ a b) (sigma₃ a b) n m := by
  let F := A.lift _ (RankOne.full_of_laws (scalar_laws a b))
  have val (n m : ℕ) : F (g (none, n, m)) = M2.t (sigma₂ a b) (sigma₃ a b) n m :=
    A.lift_gen _ (RankOne.full_of_laws (scalar_laws a b)) _
  have all : ⊤ ≤ F.range := by
    rw [← M2.adjoin_eq_top]
    apply Algebra.adjoin_le
    rintro x (rfl | ⟨m, rfl⟩)
    · exact ⟨_, val _ _⟩
    · exact ⟨_, val _ _⟩
  have onto : Function.Surjective F := fun _ => all Algebra.mem_top
  have eq : (m2ToYangian (sigma₂ a b) (sigma₃ a b)).comp F = origin a b := by
    apply A.hom_ext
    rintro ⟨s, n, m⟩
    cases s <;> simp only [AlgHom.comp_apply, F, A.lift_gen, RankOne.expand, map_smul,
      m2ToYangian_t, origin_gen]
  exact ⟨F, onto, eq, val⟩

/-- Injectivity of the first chart implies injectivity in the presentation by scalar letters. -/
theorem m2_injective_of_chart (h : Function.Injective (chart a b false)) :
    Function.Injective (m2ToYangian (sigma₂ a b) (sigma₃ a b)) := by
  obtain ⟨F, onto, eq, _⟩ := scalar_quotient a b
  intro x y he
  obtain ⟨x, rfl⟩ := onto x
  obtain ⟨y, rfl⟩ := onto y
  apply congrArg F
  apply h
  change origin a b x = origin a b y
  rw [← eq]
  exact he

end W1Infinity.YangianCharts

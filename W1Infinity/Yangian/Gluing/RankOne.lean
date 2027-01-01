module

public import W1Infinity.Yangian.Gluing.Injection

/-!
# The rank-one presentation of Gaiotto, Rapčák and Zhou

The two copies of the scalar M2 algebra glue by the relations (7.1) of
arXiv:2309.16929. The universal property below is stated entirely in
scalar generators. In the orientation with the first chart at zero,
the central generator maps to the negative of ψ₀.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.YangianCharts.GRZ

open VertexAlgebraTools W1Infinity.DoubleCurrent W1Infinity.DoubleCurrent.Parameters
open W1Infinity.DoubleCurrent.LoopShift W1Infinity.DoubleCurrent.LoopShift.Central
open GeneratingFunctions W1Infinity.Yangian W1Infinity.Yangian.AffineYangian W1Infinity.Yangian.Shifted

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "P" => Poly ℚ
local notation "a" => (MvPolynomial.X 0 : P)
local notation "b" => (MvPolynomial.X 1 : P)
local notation "s" => sigma₂ a b
local notation "p" => sigma₃ a b
local notation "M" => M2 (s) (p)
local notation "t" => M2.t (s) (p)
local notation "Y" => AffineYangian (s) (p)
local notation "g" => A.gen 1 a b

/-- The algebra over the two root parameters, with universal central charge. -/
abbrev Glued := Presented ℚ 1

/-- The glued algebra is isomorphic to the affine Yangian. This is Theorem 17 of D. Gaiotto, M. Rapčák and Y. Zhou,
arXiv:2309.16929, at matrix rank one, with the first chart at zero. -/
def equivalence : Glued ≃ₐ[P] Y := comparison

/-- Central charge in the gluing relations. -/
def charge : Glued := central ℚ 1

/-- Both copies of M2 in Yangian coordinates. -/
def pole : Bool → (M →ₐ[P] Y)
  | false => m2ToYangian (s) (p)
  | true => (flip (s) (p)).toAlgHom.comp (m2ToYangian (s) (p))

/-- Both copies in the two-chart presentation. -/
def inclusion (i : Bool) : M →ₐ[P] Glued := equivalence.symm.toAlgHom.comp (pole i)

/-- Each scalar chart embeds in the glued algebra. -/
theorem inclusion_injective (i : Bool) : Function.Injective (inclusion i) := by
  apply equivalence.symm.injective.comp
  cases i
  · exact m2ToYangian_injective _ _
  exact (flip (s) (p)).injective.comp (m2ToYangian_injective _ _)

/-- The equivalence takes the two inclusions to the two pole maps. -/
theorem equivalence_inclusion (i : Bool) (x : M) : equivalence (inclusion i x) = pole i x :=
  equivalence.apply_symm_apply _

/-- The gluing generator corresponds to minus the Yangian central charge. -/
theorem equivalence_charge : equivalence charge = -psi (s) (p) 0 := fromGluing_central

private theorem chart_map {q : A 1 a b →ₐ[P] M}
    (hq : (m2ToYangian (s) (p)).comp q = origin a b) (i : Bool) (x : A 1 a b) :
    inclusion i (q x) = copy ℚ 1 i x := by
  apply equivalence.injective
  rw [equivalence_inclusion]
  change pole i (q x) = fromGluing _
  rw [fromGluing_copy]
  have e := DFunLike.congr_fun hq x
  cases i
  · exact e
  exact congrArg (flip (s) (p)) e

/-- Each scalar generator maps to the corresponding letter in its chart. -/
theorem inclusion_t (i : Bool) (n m : ℕ) : inclusion i (t n m) = copy ℚ 1 i (g (none, n, m)) := by
  obtain ⟨q, _, hq, hv⟩ := scalar_quotient a b
  rw [← hv]
  exact chart_map hq _ _

variable {B : Type*} [Ring B] [Algebra (Poly ℚ) B]

/-- The scalar gluing relations. All products involving the central charge
are taken in the target algebra. -/
structure Relations (f : Bool → (M →ₐ[P] B)) (c : B) : Prop where
  commute : ∀ i x, c * f i x = f i x * c
  origin : f true (t 0 0) = f false (t 0 0)
  down : f true (t 1 2) = -f false (t 1 0) - p • (f true (t 0 1) * c)
  up : f true (t 1 0) = -f false (t 1 2) + p • (f false (t 0 1) * c)
  fixed : f true (t 2 2) = f false (t 2 2)
  bracket : ⁅f true (t 0 1), f false (t 0 1)⁆ = c

/-- The two injections and charge satisfy all six scalar relations. -/
theorem compatible : Relations inclusion charge where
  commute i x := (central_commute ℚ 1 (inclusion i x)).eq
  origin := by rw [inclusion_t, inclusion_t]; exact (Central.relations ℚ 1).origin
  down := by
    rw [inclusion_t, inclusion_t, inclusion_t, ← parameter a b]
    exact (Central.relations ℚ 1).down
  up := by
    rw [inclusion_t, inclusion_t, inclusion_t, ← parameter a b]
    exact (Central.relations ℚ 1).up
  fixed := by rw [inclusion_t, inclusion_t]; exact (Central.relations ℚ 1).fixed
  bracket := by
    rw [inclusion_t, inclusion_t, (Central.relations ℚ 1).scalarPole, Nat.cast_one, one_smul]
    rfl

private theorem traceless (X : Mat ℚ 1) (h : X.trace = 0) (n m : ℕ) :
    g (some (RingHom.mapMatrix (algebraMap ℚ (P)) X), n, m) = 0 := by
  have e : X 0 0 = 0 := by simpa [Matrix.trace, Fin.sum_univ_one] using h
  rw [← RankOne.expand_restrict (A.satisfies 1 a b)]
  simp [RankOne.expand, e]

/-- An algebra map from the glued algebra is precisely a compatible pair of chart maps. -/
theorem lift_unique (f : Bool → (M →ₐ[P] B)) (c : B) (h : Relations f c) :
    ∃! F : Glued →ₐ[P] B, F charge = c ∧ ∀ i x, F (inclusion i x) = f i x := by
  obtain ⟨q, onto, hq, hv⟩ := scalar_quotient a b
  let u := fun i => (f i).comp q
  have laws : Central.Laws ℚ 1 u c := by
    constructor
    · exact fun i x => h.commute i (q x)
    · simp only [u, AlgHom.comp_apply, hv, h.origin]
    · simp only [u, AlgHom.comp_apply, hv, parameter, h.down]
    · simp only [u, AlgHom.comp_apply, hv, parameter, h.up]
    · simp only [u, AlgHom.comp_apply, hv, h.fixed]
    · intro X he
      rw [traceless _ he, map_zero, map_zero]
    · intro X he
      rw [traceless _ he, map_zero, map_zero, neg_zero]
    · simp only [u, AlgHom.comp_apply, hv, h.bracket, Nat.cast_one, one_smul]
    · intro X he
      rw [traceless _ he, map_zero, lie_zero]
  refine ⟨Central.lift ℚ 1 u c laws, ⟨lift_central ℚ 1 u c laws, ?_⟩, ?_⟩
  · intro i x
    obtain ⟨y, rfl⟩ := onto x
    rw [chart_map hq, lift_copy]
    rfl
  rintro F ⟨hc, hf⟩
  apply Central.hom_ext ℚ 1
  · rw [lift_central]
    exact hc
  intro i x
  rw [lift_copy, ← chart_map hq]
  exact hf i (q x)

end W1Infinity.YangianCharts.GRZ

module

public import W1Infinity.BRST.LineOperators.LeadingTerms.HomWeights
public import W1Infinity.BRST.LineOperators.Spaces.MatterSpaces
public import W1Infinity.BRST.LineOperators.Weights.LineEnergy

import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The leading part of the line spaces, `N = M`

Let `Ψ` be irrational, and let `ρ` be a representation of `𝔤𝔩(M|L)` with a finite basis `J`. The matter module is
`V^Ψ_ρ ⊗ Sb`, where `V^Ψ_ρ` is the Weyl module and `Sb` is the algebra of the free pairs `y_a`, `x_a`. This file
contains a linear map `θ` from the matter module to `ρ ⊗ F`, where `F` is the free supercommutative algebra of the
letters `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` (`LineFree K 0 p`). It is injective on the singular vectors for the total currents, and it
commutes with the action of `𝔤𝔩(M|L)`. So it embeds the line space `Hom_{𝔤[t]}(σ, V^Ψ_ρ ⊗ Sb)` in the space of the
equivariant maps from `σ` to `ρ ⊗ F`.

* `pairLetters`: the linear map from `Sb` to `F` that maps every word in the creation operators to the same word. It is
  injective (`pairLetters_injective`), and it commutes with the action of `𝔤𝔩(M|L)` (`pairLetters_bilinear`).
* `GlRep.weylTop`: the projection of the Weyl module to its top `ρ`. The kernel consists of the combinations of the
  vectors `X_x₍ₘ₎u` with currents `X_x` and `m < 0`. The map commutes with the action of `𝔤𝔩(M|L)`
  (`GlRep.weylTop_zeroMode`).
* `matterLeading`: the map `θ`, which is the tensor product of these two maps.
* `matterLineEnergy`: the energy operator for the *line weight*. For this weight the currents and `x_a` have the weight
  one, `y_a` and the letters of `ρ` have the weight zero. The map `θ` maps it to the weight on `ρ ⊗ F` for which
  `x_a₍₋ᵢ₎` has the weight `i` and `y_a₍₋ᵢ₎` the weight `i - 1` (`lineWeight`). In contrast to the conformal weights, it
  is not counted in units of `1/2`. The operator is a weight operator in the sense of `HomWeights`
  (`isWeightOperator_matterLineEnergy`).
* `isLeadingMap_matterLeading`: **the map `θ` is a leading map** in the sense of `HomWeights`: it is injective on the
  singular vectors of the matter module, it commutes with the action of `𝔤𝔩(M|L)`, and it preserves the weights.

*Proof of the injectivity.* Let `v` be a singular vector of the matter module with `θ(v) = 0`. The map of the second
factor is injective, so the projection of the first factor to the top annihilates `v`. The kernel of this projection is
spanned by the images of the creation modes, so `v` belongs to the tensor product of this space with `Sb`. A singular
vector for the total currents with this property is zero (`eq_zero_of_singular_tensor`).
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open VertexAlgebraTools VertexSuperAlgebra LinearOPE
open GeneralLinear (isSugawaraForm_glForm)
open scoped TensorProduct

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [DecidableEq I]

/-! ### The free pairs as polynomials -/

section Pairs

variable (K) (p : I → Parity)

omit [Algebra ℚ K] in
/-- The operator products of the free pairs contain no currents. -/
private theorem pairOPE_lin (a b : I ⊕ I) : (pairOPE K p).lin a b = 0 := rfl

/-- There is a linear map from the algebra of the free pairs to the polynomials in the letters `x_a`, `y_a` that maps
every word in the creation operators to the same word. -/
theorem exists_pairLetters : ∃ ζ : FreePairs K p →ₗ[K] LineFree K 0 p, ζ (Voa.vac _) = Voa.vac _ ∧
    ∀ a m v, m < 0 → ζ (Voa.op _ a m v) = Voa.op _ (.inr a) m (ζ v) :=
  exists_creationLift (pairOPE_isLie p) (pairOPE_lin K p)
    (fun a m => Voa.op (commOPE K (linePar 0 p)) (.inr a) m) (fun _ _ m n _ _ v => comm_op_op _ _ m n v) _

/-- **The free pairs as polynomials.** The linear map from the algebra `Sb` of the free pairs to the free
supercommutative algebra of the letters `x_a₍₋ᵢ₎`, `y_a₍₋ᵢ₎` that maps every word in the creation operators to the same
word. -/
def pairLetters : FreePairs K p →ₗ[K] LineFree K 0 p := (exists_pairLetters K p).choose

/-- The vacuum corresponds to the polynomial `1`. -/
theorem pairLetters_vac : pairLetters K p (Voa.vac _) = Voa.vac _ := (exists_pairLetters K p).choose_spec.1

variable {K p}

/-- The creation operators correspond to the multiplication by the letters. -/
theorem pairLetters_op (a : I ⊕ I) {m : ℤ} (hm : m < 0) (v : FreePairs K p) :
    pairLetters K p (Voa.op _ a m v) = Voa.op _ (.inr a) m (pairLetters K p v) :=
  (exists_pairLetters K p).choose_spec.2 a m v hm

/-- **The map of the free pairs to the polynomials is injective.** -/
theorem pairLetters_injective : Function.Injective (pairLetters K p) := by
  -- the inverse map is defined by the creation operators of the pairs
  obtain ⟨β, h1, h2⟩ := exists_freeLift (par := linePar 0 p)
    (fun g m => Sum.elim (fun k : Fin 0 => k.elim0) (fun a => Voa.op (pairOPE K p) a m) g)
    (by
      rintro (k | a) (l | b) m n hm hn v
      · exact k.elim0
      · exact k.elim0
      · exact l.elim0
      · refine (Voa.op_op (D := pairOPE K p) a b m n v).trans ?_
        have h : (pairOPE K p).const a b m n = 0 := by
          rw [LinearOPE.const, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        rw [h, zero_smul, add_zero, pairOPE_lin, map_zero, add_zero]
        rfl) (Voa.vac (pairOPE K p))
  refine Function.LeftInverse.injective (g := β) fun v => ?_
  refine Voa.linearMap_ext (f := β ∘ₗ pairLetters K p) (g := LinearMap.id) ?_ (fun a m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, pairLetters_vac, h1]; rfl
  · have hv' : β (pairLetters K p v) = v := hv
    rw [LinearMap.comp_apply, pairLetters_op a hm, h2 _ _ _ hm, hv']
    rfl

/-- **The map to the polynomials commutes with the action of `𝔤𝔩(M|L)`**, which is given by the zero modes of the
bilinears `y_a x_b` on the free pairs. -/
theorem pairLetters_bilinear (x : I × I) (v : FreePairs K p) :
    pairLetters K p (prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) x) v) =
      lineDer K 0 p x (pairLetters K p v) := by
  have h := gen_hasOPE (pairOPE K p)
  refine Voa.linearMap_ext (f := pairLetters K p ∘ₗ prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) x))
    (g := lineDer K 0 p x ∘ₗ pairLetters K p) ?_ (fun g m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, pairLetters_vac, lineDer_vac]
    exact (congrArg _ (prod_vac_nonneg _ _ le_rfl)).trans (map_zero _)
  · have hv' : pairLetters K p (prod (𝕜 := K) 0 (bilinear K (Voa.gen (pairOPE K p)) x) v) =
        lineDer K 0 p x (pairLetters K p v) := hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairLetters_op g hm, lineDer_op, ← hv', ← Voa.prod_gen,
      prod_zero_deriv (𝕜 := K) v m (bilinear_homog h x) (h.homog g), map_add, map_smul, Voa.prod_gen,
      pairLetters_op g hm, add_comm]
    congr 1
    rcases g with c | c
    · have h1 := bilinear_x h x c 0
      rw [Nat.cast_zero] at h1
      rw [h1]
      change _ = Finsupp.linearCombination K _ (if x.1 = c then _ else (0 : (Fin 0 ⊕ (I ⊕ I)) →₀ K))
      by_cases e : x.1 = c
      · rw [ite_eq_left ⟨rfl, e⟩, ite_eq_left e, map_smul, LinearMap.smul_apply, map_smul, map_smul,
          Finsupp.linearCombination_single, one_smul, Voa.prod_gen, pairLetters_op _ hm]
      · rw [ite_eq_right (fun h => e h.2), ite_eq_right e, map_zero, LinearMap.zero_apply, map_zero, map_zero]
    · have h1 := bilinear_y h x c 0
      rw [Nat.cast_zero] at h1
      rw [h1]
      change _ = Finsupp.linearCombination K _ (if x.2 = c then _ else (0 : (Fin 0 ⊕ (I ⊕ I)) →₀ K))
      by_cases e : x.2 = c
      · rw [ite_eq_left ⟨rfl, e⟩, ite_eq_left e, Finsupp.linearCombination_single, one_smul, Voa.prod_gen,
          pairLetters_op _ hm]
      · rw [ite_eq_right (fun h => e h.2), ite_eq_right e, map_zero, LinearMap.zero_apply, map_zero, map_zero]

variable (K p) in
/-- **The line weight on the free pairs**: `x_a` has the weight one and `y_a` the weight zero. -/
def pairLineWeight : Weight (pairOPE K p) where
  scale := 1
  wt := Sum.elim (fun _ => 1) fun _ => 0
  lin _ _ _ h := by simp [pairOPE] at h
  simple a b h := by rcases a with i | i <;> rcases b with j | j <;> simp_all [pairOPE]
  double _ _ _ := rfl

/-- The map to the polynomials preserves the weights. -/
theorem pairLetters_energy (v : FreePairs K p) :
    pairLetters K p ((pairLineWeight K p).energy v) = (lineWeight K 0 p).energy (pairLetters K p v) := by
  refine Voa.linearMap_ext (f := pairLetters K p ∘ₗ (pairLineWeight K p).energy)
    (g := (lineWeight K 0 p).energy ∘ₗ pairLetters K p) ?_ (fun g m v hm hv => ?_) v
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, pairLetters_vac, Weight.energy_vac, Weight.energy_vac, map_zero]
  · have hv' : pairLetters K p ((pairLineWeight K p).energy v) = (lineWeight K 0 p).energy (pairLetters K p v) := hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pairLetters_op g hm, Weight.energy_op, Weight.energy_op, map_add,
      map_smul, pairLetters_op g hm, pairLetters_op g hm, hv']
    rcases g with c | c <;> rfl

end Pairs

/-! ### The top of the Weyl module -/

section Weyl

variable {p : I → Parity} [Fintype I] (ρ : GlRep K p J) (Ψ : K)

/-- The embedding of the representation in the Weyl module has a left inverse. -/
theorem _root_.VertexAlgebraTools.GlRep.exists_topInv :
    ∃ g : ρ.Ext (Ψ - sdim K p) 1 →ₗ[K] (J →₀ K), g ∘ₗ ρ.top Ψ = LinearMap.id :=
  LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr (ρ.top_injective Ψ))

/-- **The projection of the Weyl module to its top**, for irrational `Ψ` and a finite basis of `ρ`. An element `v` of
the Weyl module is the sum of a combination of the letters and of a combination of vectors `X_x₍ₘ₎u` with currents `X_x`
and `m < 0`. The map takes the first summand, which is a vector of the representation `ρ`. (It is defined as the
projection to the singular vectors, followed by a left inverse of the embedding of `ρ`.) -/
def _root_.VertexAlgebraTools.GlRep.weylTop : ρ.Ext (Ψ - sdim K p) 1 →ₗ[K] (J →₀ K) :=
  (ρ.exists_topInv Ψ).choose ∘ₗ singularProj (ρ.currents (Ψ - sdim K p) 1)

/-- **The line weight on the affine algebra with letters**: the currents have the weight one, and the letters the weight
zero. -/
def _root_.VertexAlgebraTools.GlRep.lineWeight :
    Weight ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1)) :=
  Weight.extend (D := glOPE p (Ψ - sdim K p) 1)
    { scale := 1
      wt := fun _ => 1
      lin := fun _ _ _ _ => rfl
      simple := fun _ _ _ => rfl
      double := fun _ _ h => absurd rfl h }
    (ρ.letters (Ψ - sdim K p) 1) (fun _ => 0) fun _ _ _ _ => rfl

variable {ρ Ψ}

omit [Algebra ℚ K] in
/-- The letters have the weight zero. -/
theorem _root_.VertexAlgebraTools.GlRep.lineWeight_top (u : J →₀ K) : (ρ.lineWeight Ψ).energy (ρ.top Ψ u) = 0 := by
  have h : (ρ.lineWeight Ψ).energy ∘ₗ ρ.top Ψ = 0 := Finsupp.lhom_ext fun j r => by
    rw [LinearMap.comp_apply, ← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul, GlRep.top,
      letterMap_single]
    change r • (ρ.lineWeight Ψ).energy (Voa.gen _ (.inr j)) = 0
    rw [Weight.energy_gen]
    change r • (((0 : ℕ) : K) • _) = 0
    rw [Nat.cast_zero, zero_smul, smul_zero]
  exact LinearMap.congr_fun h u

/-- The commutator of the energy operator with the modes of the currents. -/
theorem _root_.VertexAlgebraTools.GlRep.lineWeight_prod (x : I × I) (m : ℤ) (v : ρ.Ext (Ψ - sdim K p) 1) :
    (ρ.lineWeight Ψ).energy (prod (𝕜 := K) m ((ρ.currents (Ψ - sdim K p) 1).X x) v) =
      (-m : K) • prod (𝕜 := K) m ((ρ.currents (Ψ - sdim K p) 1).X x) v +
        prod (𝕜 := K) m ((ρ.currents (Ψ - sdim K p) 1).X x) ((ρ.lineWeight Ψ).energy v) := by
  rw [GlRep.currents_prod, GlRep.currents_prod, Weight.energy_op]
  congr 2
  change (((1 : ℕ) - (1 : ℕ) * (m + 1) : ℤ) : K) = _
  push_cast; ring

/-- The energy operator maps the Weyl module to itself. -/
theorem _root_.VertexAlgebraTools.GlRep.lineWeight_mem {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    (ρ.lineWeight Ψ).energy v ∈ ρ.weylModule Ψ := by
  refine (GlRep.weylModule_le (S := ρ.weylModule Ψ ⊓ (ρ.weylModule Ψ).comap (ρ.lineWeight Ψ).energy) (fun u => ?_)
    (fun x m _ v hv => ?_) hv).2
  · refine ⟨ρ.top_mem_weylModule Ψ u, ?_⟩
    change (ρ.lineWeight Ψ).energy _ ∈ ρ.weylModule Ψ
    rw [GlRep.lineWeight_top]; exact zero_mem _
  · refine ⟨ρ.currents_mem_weylModule Ψ x m hv.1, ?_⟩
    change (ρ.lineWeight Ψ).energy _ ∈ ρ.weylModule Ψ
    rw [GlRep.lineWeight_prod]
    exact add_mem (Submodule.smul_mem _ _ (ρ.currents_mem_weylModule Ψ x m hv.1)) (ρ.currents_mem_weylModule Ψ x m hv.2)

variable [Finite J] (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ)
include hΨ

/-- **The vector `weylTop v` of the representation is the projection of `v` to the singular vectors.** -/
theorem _root_.VertexAlgebraTools.GlRep.top_weylTop {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    ρ.top Ψ (ρ.weylTop Ψ v) = singularProj (ρ.currents (Ψ - sdim K p) 1) v := by
  have h0 := isSugawaraForm_glForm K p Ψ
  have G := ρ.graded (Ψ - sdim K p) 1
  have h1 := singularProj_mem hΨ h0 G (fun a m _ hu => ρ.currents_mem_weylModule Ψ a m hu) hv
  have h2 := singularProj_mem_singularVectors (isCompl_singularVectors hΨ h0 G) v
  obtain ⟨u, hu⟩ := GlRep.weyl_singular hΨ h1 (mem_singularVectors.mp h2)
  have h3 : (ρ.exists_topInv Ψ).choose (ρ.top Ψ u) = u := LinearMap.congr_fun (ρ.exists_topInv Ψ).choose_spec u
  rw [GlRep.weylTop, LinearMap.comp_apply, ← hu, h3]

/-- The projection to the top is the identity on the letters. -/
theorem _root_.VertexAlgebraTools.GlRep.weylTop_top (u : J →₀ K) : ρ.weylTop Ψ (ρ.top Ψ u) = u := by
  refine ρ.top_injective Ψ ?_
  rw [GlRep.top_weylTop hΨ (ρ.top_mem_weylModule Ψ u)]
  exact singularProj_of_singular (isCompl_singularVectors hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded _ _))
    (mem_singularVectors.mpr fun a n => ρ.currents_pos_top Ψ a n u)

/-- **The projection to the top commutes with the action of `𝔤𝔩(M|L)`.** -/
theorem _root_.VertexAlgebraTools.GlRep.weylTop_zeroMode (x : I × I) {v : ρ.Ext (Ψ - sdim K p) 1}
    (hv : v ∈ ρ.weylModule Ψ) :
    ρ.weylTop Ψ (prod (𝕜 := K) 0 ((ρ.currents (Ψ - sdim K p) 1).X x) v) = ρ.op x (ρ.weylTop Ψ v) := by
  refine ρ.top_injective Ψ ?_
  rw [GlRep.top_weylTop hΨ (ρ.currents_mem_weylModule Ψ x 0 hv), ← GlRep.currents_zero_top, GlRep.top_weylTop hΨ hv]
  exact singularProj_zeroMode (isCompl_singularVectors hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded _ _)) x v

/-- **The projection to the top annihilates the vectors of positive weight.** -/
theorem _root_.VertexAlgebraTools.GlRep.weylTop_energy {v : ρ.Ext (Ψ - sdim K p) 1} (hv : v ∈ ρ.weylModule Ψ) :
    ρ.weylTop Ψ ((ρ.lineWeight Ψ).energy v) = 0 := by
  refine ρ.top_injective Ψ ?_
  rw [GlRep.top_weylTop hΨ (GlRep.lineWeight_mem hv), map_zero, ← singularProj_energy
    (isCompl_singularVectors hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded _ _)) GlRep.lineWeight_prod v,
    ← GlRep.top_weylTop hΨ hv, GlRep.lineWeight_top]

/-- The projection to the top maps homogeneous vectors to homogeneous vectors: on the image of a vector of the parity
`q` the sign operator for the parity `r` is the sign `(-1)^{rq}`. -/
theorem _root_.VertexAlgebraTools.GlRep.signOp_weylTop {q : Parity} (r : Parity) {v : ρ.Ext (Ψ - sdim K p) 1}
    (hv : v ∈ ρ.weylModule Ψ)
    (hq : proj (𝕜 := K) q v = v) : ρ.signOp r (ρ.weylTop Ψ v) = Parity.koszulSign K r q • ρ.weylTop Ψ v := by
  have h := isCompl_singularVectors hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded (Ψ - sdim K p) 1)
  -- the projection of a combination of letters to the parity `q`
  have h1 : ∀ u : J →₀ K, proj (𝕜 := K) q (ρ.top Ψ u) = ρ.top Ψ (u.filter fun j => ρ.par j = q) := fun u => by
    induction u using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.filter_zero, map_zero]
    | add u v hu hv => rw [map_add, map_add, hu, hv, Finsupp.filter_add, map_add]
    | single j c =>
      have h2 : ρ.top Ψ (Finsupp.single j c) = c • letterVec (ρ.letters (Ψ - sdim K p) 1) j := by
        rw [← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, GlRep.top, letterMap_single, smul_eq_mul,
          mul_one]
      have h3 := Voa.gen_homog ((glOPE p (Ψ - sdim K p) 1).extend (ρ.letters (Ψ - sdim K p) 1)) (.inr j)
      by_cases e : ρ.par j = q
      · rw [Finsupp.filter_single_of_pos (fun j => ρ.par j = q) e, h2, map_smul, ← e]
        exact congrArg _ h3
      · rw [Finsupp.filter_single_of_neg (fun j => ρ.par j = q) e, h2, map_smul, map_zero]
        rw [show proj (𝕜 := K) q (letterVec (ρ.letters (Ψ - sdim K p) 1) j) = 0 from
          proj_eq_zero_of_homog (Ne.symm e) h3, smul_zero]
  have h2 : (ρ.weylTop Ψ v).filter (fun j => ρ.par j = q) = ρ.weylTop Ψ v := ρ.top_injective Ψ (by
    rw [← h1, GlRep.top_weylTop hΨ hv, singularProj_proj h, hq])
  ext j
  rw [GlRep.signOp_apply, Finsupp.smul_apply, smul_eq_mul]
  by_cases e : ρ.par j = q
  · rw [e]
  · rw [← h2, Finsupp.filter_apply_neg (fun j => ρ.par j = q) _ e, mul_zero, mul_zero]

end Weyl

/-! ### The leading map -/

section Matter

variable {p : I → Parity} [Fintype I] (Ψ : K) (ρ : GlRep K p J)

/-- **The energy operator for the line weight** on the matter algebra with letters. The currents and the letters `x_a`
have the weight one, the letters `y_a` and the letters of the representation `ρ` have the weight zero. -/
def matterLineEnergy : Module.End K (MatterExt Ψ ρ) := tensorEnergy (ρ.lineWeight Ψ) (pairLineWeight K p)

/-- The energy operator for the line weight on a pure tensor. -/
theorem matterLineEnergy_tmul (u : ρ.Ext (Ψ - sdim K p) 1) (w : FreePairs K p) : matterLineEnergy Ψ ρ (u ⊗ₜ w) =
    (ρ.lineWeight Ψ).energy u ⊗ₜ w + u ⊗ₜ (pairLineWeight K p).energy w := rfl

/-- **The leading map for `N = M`.** The matter module is `V^Ψ_ρ ⊗ Sb`. On the first factor take the projection to the
top `ρ` of the Weyl module, and write the elements of the second factor as polynomials in the letters `x_a₍₋ᵢ₎`,
`y_a₍₋ᵢ₎`. -/
def matterLeading : MatterExt Ψ ρ →ₗ[K] (J →₀ K) ⊗[K] LineFree K 0 p :=
  TensorProduct.map (ρ.weylTop Ψ) (pairLetters K p)

/-- The leading map on a pure tensor. -/
theorem matterLeading_tmul (u : ρ.Ext (Ψ - sdim K p) 1) (w : FreePairs K p) :
    matterLeading Ψ ρ (u ⊗ₜ w) = ρ.weylTop Ψ u ⊗ₜ pairLetters K p w := rfl

/-- The total currents are the sums of the currents in the affine algebra and of the bilinears in the free pairs. -/
theorem matterExtCurrents_X (x : I × I) : (matterExtCurrents Ψ ρ).X x =
    (ρ.currents (Ψ - sdim K p) 1).X x ⊗ₜ vac (𝕜 := K) + vac (𝕜 := K) ⊗ₜ bilinear K (Voa.gen (pairOPE K p)) x := by
  change matterIncl Ψ ρ (totalCurrent p Ψ x) = _
  rw [totalCurrent, map_add, matterIncl_tmul, matterIncl_tmul, extendHom_gen, VertexAlgHom.map_vac]
  rfl

variable {Ψ ρ}

/-- **The modes of the total currents on a pure tensor** `u ⊗ w` with a homogeneous vector `u`. -/
theorem matterExtCurrents_tmul (x : I × I) (m : ℤ) {q : Parity} {u : ρ.Ext (Ψ - sdim K p) 1}
    (hq : proj (𝕜 := K) q u = u) (w : FreePairs K p) :
    prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x) (u ⊗ₜ w) =
      prod (𝕜 := K) m ((ρ.currents (Ψ - sdim K p) 1).X x) u ⊗ₜ w + Parity.koszulSign K (p x.1 + p x.2) q •
        (u ⊗ₜ prod (𝕜 := K) m (bilinear K (Voa.gen (pairOPE K p)) x) w) := by
  rw [matterExtCurrents_X, map_add, LinearMap.add_apply, tensor_prod_vac_right_tmul,
    tensor_prod_vac_left_homog_tmul m (bilinear_homog (gen_hasOPE (pairOPE K p)) x) hq]

omit [Fintype I] in
/-- The commutator of the energy operator with the modes of the bilinears. -/
private theorem pairLineWeight_prod (x : I × I) (m : ℤ) (w : FreePairs K p) :
    (pairLineWeight K p).energy (prod (𝕜 := K) m (bilinear K (Voa.gen (pairOPE K p)) x) w) =
      (-m : K) • prod (𝕜 := K) m (bilinear K (Voa.gen (pairOPE K p)) x) w +
        prod (𝕜 := K) m (bilinear K (Voa.gen (pairOPE K p)) x) ((pairLineWeight K p).energy w) := by
  have h : (pairLineWeight K p).energy (bilinear K (Voa.gen (pairOPE K p)) x) =
      bilinear K (Voa.gen (pairOPE K p)) x := by
    rw [bilinear, Weight.energy_prod, Weight.energy_gen, Weight.energy_gen]
    change prod (𝕜 := K) (-1) (((0 : ℕ) : K) • _) _ + prod (𝕜 := K) (-1) _ (((1 : ℕ) : K) • _) - _ = _
    rw [Nat.cast_zero, zero_smul, map_zero, LinearMap.zero_apply, Nat.cast_one, one_smul]
    simp
  rw [Weight.energy_prod, h]
  change _ + _ - (((1 : ℕ) * (m + 1) : ℤ) : K) • _ = _
  push_cast
  module

variable (Ψ ρ) in
/-- **The energy operator for the line weight is a weight operator** for the total currents on the matter module. -/
theorem isWeightOperator_matterLineEnergy :
    IsWeightOperator (matterExtCurrents Ψ ρ) (matterModule Ψ ρ) (matterLineEnergy Ψ ρ) where
  comm x m v := by
    have hv : v ∈ tmulSpan (⊤ : Submodule K (ρ.Ext (Ψ - sdim K p) 1)) (⊤ : Submodule K (FreePairs K p)) := by
      rw [VertexAlgebraTools.tmulSpan_top]; exact Submodule.mem_top
    refine LinearMap.mem_eqLocus.mp (VertexAlgebraTools.tmulSpan_le (S := LinearMap.eqLocus
      (matterLineEnergy Ψ ρ ∘ₗ prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x))
      (prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x) ∘ₗ matterLineEnergy Ψ ρ -
        (m : K) • prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x)))
      VertexAlgebraTools.isSuperSubspace_top (fun q u _ hq w _ => ?_) hv)
    have hq' : proj (𝕜 := K) q ((ρ.lineWeight Ψ).energy u) = (ρ.lineWeight Ψ).energy u := by
      rw [← Weight.energy_proj, hq]
    change matterLineEnergy Ψ ρ (prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x) (u ⊗ₜ w)) =
      prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x) (matterLineEnergy Ψ ρ (u ⊗ₜ w)) -
        (m : K) • prod (𝕜 := K) m ((matterExtCurrents Ψ ρ).X x) (u ⊗ₜ w)
    rw [matterExtCurrents_tmul x m hq, map_add, map_smul, matterLineEnergy_tmul, matterLineEnergy_tmul,
      matterLineEnergy_tmul, map_add, matterExtCurrents_tmul x m hq', matterExtCurrents_tmul x m hq,
      GlRep.lineWeight_prod, pairLineWeight_prod, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    module
  mem v hv := by
    refine VertexAlgebraTools.tmulSpan_le (S := (matterModule Ψ ρ).comap (matterLineEnergy Ψ ρ))
      (fun q _ hu => ρ.proj_mem_weylModule Ψ q hu) (fun q u hu _ w _ => ?_) hv
    change matterLineEnergy Ψ ρ (u ⊗ₜ w) ∈ matterModule Ψ ρ
    rw [matterLineEnergy_tmul]
    exact add_mem (VertexAlgebraTools.tmul_mem_tmulSpan (GlRep.lineWeight_mem hu) Submodule.mem_top)
      (VertexAlgebraTools.tmul_mem_tmulSpan hu Submodule.mem_top)
  le_iSup := by
    refine le_trans le_top fun v _ => ?_
    set S := ⨆ w : ℤ, Module.End.eigenspace (matterLineEnergy Ψ ρ) (w : K)
    induction v using TensorProduct.inductionOn with
    | add x y hx hy => exact add_mem (hx Submodule.mem_top) (hy Submodule.mem_top)
    | tmul u w =>
      -- both factors are sums of eigenvectors
      have h1 : ∀ b, ∀ w ∈ (pairLineWeight K p).wtSpace b, ∀ u, u ⊗ₜ w ∈ S := fun b w hw u => by
        have hu : u ∈ ⨆ a, (ρ.lineWeight Ψ).wtSpace a := (ρ.lineWeight Ψ).iSup_wtSpace ▸ Submodule.mem_top
        refine (iSup_le fun a u hu => ?_ : ⨆ a, (ρ.lineWeight Ψ).wtSpace a ≤
          S.comap ((TensorProduct.mk K _ (FreePairs K p)).flip w)) hu
        refine Submodule.mem_iSup_of_mem ((a : ℤ) + b) (Module.End.mem_eigenspace_iff.mpr ?_)
        change matterLineEnergy Ψ ρ (u ⊗ₜ w) = _ • (u ⊗ₜ w)
        rw [matterLineEnergy_tmul, (Weight.mem_wtSpace _).mp hu, (Weight.mem_wtSpace _).mp hw,
          ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, ← add_smul]
        push_cast
        rfl
      have hw : w ∈ ⨆ b, (pairLineWeight K p).wtSpace b := (pairLineWeight K p).iSup_wtSpace ▸ Submodule.mem_top
      exact (iSup_le fun b w hw => h1 b w hw u : ⨆ b, (pairLineWeight K p).wtSpace b ≤
        S.comap (TensorProduct.mk K _ (FreePairs K p) u)) hw

variable (Ψ ρ) in
/-- **The leading map for `N = M` is a leading map**, if `Ψ` is irrational: it is injective on the singular vectors of
the matter module, it commutes with the action of `𝔤𝔩(M|L)`, and it preserves the weights. -/
theorem isLeadingMap_matterLeading [Finite J] (hΨ : ∀ q : ℚ, algebraMap ℚ K q ≠ Ψ) :
    IsLeadingMap (matterExtCurrents Ψ ρ) (matterModule Ψ ρ) (matterLineEnergy Ψ ρ) ρ (fun _ => 0)
      (matterLeading Ψ ρ) where
  eq_zero v hv hs h0 := by
    -- the projection to the top in the first factor vanishes
    have h1 : (ρ.weylTop Ψ).rTensor (FreePairs K p) v = 0 := by
      have h2 : (pairLetters K p).lTensor (J →₀ K) ((ρ.weylTop Ψ).rTensor (FreePairs K p) v) = 0 := by
        rw [← LinearMap.comp_apply, LinearMap.lTensor_comp_rTensor]; exact h0
      exact Module.Flat.lTensor_preserves_injective_linearMap _ pairLetters_injective (h2.trans (map_zero _).symm)
    -- so the vector is a combination of images of creation modes in the first factor
    have h3 := matterModule_eq (f := (creationImage (ρ.currents (Ψ - sdim K p) 1)).mkQ.rTensor (FreePairs K p))
      (g := ((creationImage (ρ.currents (Ψ - sdim K p) 1)).mkQ ∘ₗ ρ.top Ψ).rTensor (FreePairs K p) ∘ₗ
        (ρ.weylTop Ψ).rTensor (FreePairs K p)) (fun q u hu _ w => ?_) hv
    · rw [LinearMap.comp_apply, h1, map_zero] at h3
      exact eq_zero_of_singular_tensor hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded _ _) (pairWeight p) rfl
        (bilinear_homog (gen_hasOPE (pairOPE K p)))
        (fun x => (pairWeight p).prod_mem_wtSpace
          ((pairWeight p).mem_wtSpace.mpr ((pairWeight p).energy_gen (.inr x.1)))
          ((pairWeight p).mem_wtSpace.mpr ((pairWeight p).energy_gen (.inl x.2))) (by simp [pairWeight]))
        (fun x n => by rw [← matterExtCurrents_X]; exact mem_singularVectors.mp hs x n) h3
    · rw [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul,
        LinearMap.comp_apply, GlRep.top_weylTop hΨ hu]
      congr 1
      refine (Submodule.Quotient.eq _).mpr ?_
      exact sub_singularProj_mem (isCompl_singularVectors hΨ (isSugawaraForm_glForm K p Ψ) (ρ.graded _ _)) u
  zeroMode v hv x := by
    refine matterModule_eq (T := (J →₀ K) ⊗[K] LineFree K 0 p)
      (f := matterLeading Ψ ρ ∘ₗ prod (𝕜 := K) 0 ((matterExtCurrents Ψ ρ).X x))
      (g := LinearMap.comp (lineOp 0 ρ x) (matterLeading Ψ ρ)) (fun q u hu hq w => ?_) hv
    rw [LinearMap.comp_apply, LinearMap.comp_apply, matterExtCurrents_tmul x 0 hq, map_add, map_smul,
      matterLeading_tmul, matterLeading_tmul, matterLeading_tmul, lineOp_tmul, GlRep.weylTop_zeroMode hΨ x hu,
      pairLetters_bilinear, GlRep.signOp_weylTop hΨ _ hu hq, TensorProduct.smul_tmul']
  energy v hv := by
    refine matterModule_eq (T := (J →₀ K) ⊗[K] LineFree K 0 p) (f := matterLeading Ψ ρ ∘ₗ matterLineEnergy Ψ ρ)
      (g := LinearMap.comp (lineEnergy 0 p (fun _ : J => 0)) (matterLeading Ψ ρ)) (fun q u hu hq w => ?_) hv
    have h1 : wtOp K (fun _ : J => 0) (ρ.weylTop Ψ u) = 0 := by
      ext j
      rw [wtOp_apply, Int.cast_zero, zero_mul]; rfl
    rw [LinearMap.comp_apply, LinearMap.comp_apply, matterLineEnergy_tmul, map_add, matterLeading_tmul,
      matterLeading_tmul, matterLeading_tmul, lineEnergy_tmul, GlRep.weylTop_energy hΨ hu, h1, pairLetters_energy]

end Matter

end W1Infinity.BRST

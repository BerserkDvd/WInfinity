module

public import VertexAlgebraTools.ModeLocalization.Borcherds
public import VertexAlgebraTools.Modules.SignOperators

/-!
# The localization of a module over a vertex superalgebra at a mode of an even vector

Let `S` be a module over a vertex superalgebra `V` on the space `M`, let `u ∈ V` be even and ad-nilpotent
(`IsAdNilpotent`), let `P ∈ ℤ` and `e = u₍P₎`. The modes of `S` extend to the localization `M[e⁻¹]`, and they satisfy
the Borcherds identity there (`ModeLocalization.Borcherds`).

* `locModule`: **the localized module** on `M[e⁻¹]`.
* `twistModule`: **the twist of the module at `e`**, that is the quotient `T_e(M) = M[e⁻¹]/M` by the image of `M`, which
  is stable under all modes.
* `ModuleSign.loc`, `ModuleSign.twist`: **a sign operator `σ` of `S` extends to both modules.** Since `u` is even,
  `σ` commutes with `e`, so it acts on `M[e⁻¹]`, and it preserves the image of `M`.

The twist `T_e(M)` is a module over `V` in the ordinary sense. It is not a module twisted by an automorphism, which is
the usual meaning of the words twisted module.

*Proof.* The truncation and the vacuum axioms hold for the extended modes because the extension is multiplicative
(`exists_loc_act_eq_zero`, `locAct_one`). The Borcherds identity is `Loc.locActs_borcherds`. The properties of the
sign operators are relations between elements of `adNil e`, and the extension to `M[e⁻¹]` is multiplicative.

*Sources.* For a root vector of an affine Lie algebra the twist preserves the smooth modules: Futorny and Křižka,
*Positive energy representations of affine vertex algebras*, arXiv:2002.05586v1, Theorem 4.9. For the modes `s₍₋₁₎` of
vectors `s` of weight zero in an algebra with weights `≥ 0`: Arakawa, Dai and Song, *Faithful localization of vertex
algebra modules*, arXiv:2610.34953v1, Lemma 3.10. The algebra itself is localized in Malikov, Schechtman and Vaintrob,
arXiv:math/9803041v7, Section 3.4 (free fields), and Borisov, arXiv:math/9809094v2, Proposition 3.5.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools.ModeLocalization

open VertexSuperAlgebra

variable {R V M : Type*} [Field R] [Algebra ℚ R] [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V]
  [AddCommGroup M] [Module R M] (S : VertexSuperModule R V M) {u : V} (hu : proj (𝕜 := R) Parity.even u = u)
  (P : ℤ) (hnil : IsAdNilpotent R u)

/-- **The localization of the module at the mode `u₍P₎`.** -/
def locModule : VertexSuperModule R V (Loc (S.act P u)) where
  act := locActs S hu P hnil
  truncation a w := exists_loc_act_eq_zero S hu P hnil a w
  vac_neg_one w := by
    have h : actAdNil S hu P hnil (-1) (vac (𝕜 := R)) = 1 :=
      Subtype.ext (LinearMap.ext fun v => S.vac_neg_one v)
    change locAct _ (actAdNil S hu P hnil (-1) (vac (𝕜 := R))) w = w
    rw [h, locAct_one]
    rfl
  vac_ne n w hn := by
    have h : actAdNil S hu P hnil n (vac (𝕜 := R)) = 0 :=
      Subtype.ext (LinearMap.ext fun v => S.vac_ne n v hn)
    change locAct _ (actAdNil S hu P hnil n (vac (𝕜 := R))) w = 0
    rw [h, map_zero, LinearMap.zero_apply]
  borcherds w m n k ha hb := sub_eq_zero.mp (Loc.locActs_borcherds S hu P hnil w m n k ha hb)

/-- The image of `M` in the localization is stable under all modes. -/
theorem locOf_range_stable (n : ℤ) (a : V) :
    ∀ w ∈ LinearMap.range (locOf (S.act P u)), (locModule S hu P hnil).act n a w ∈ LinearMap.range (locOf _) := by
  rintro w ⟨m, rfl⟩
  exact ⟨_, (locActs_locOf S hu P hnil n a m).symm⟩

/-- **The twist `T_e(M) = M[e⁻¹]/M` of the module** at the mode `e = u₍P₎`. -/
def twistModule : VertexSuperModule R V (Tw (S.act P u)) :=
  (locModule S hu P hnil).quotient (N := LinearMap.range (locOf (S.act P u))) (locOf_range_stable S hu P hnil)

/-! ### Sign operators -/

variable {S}

include hu in
/-- **A sign operator commutes with the mode `u₍P₎` of an even vector.** -/
theorem _root_.VertexAlgebraTools.ModuleSign.commute_sign (σ : ModuleSign S) :
    Commute (S.act P u) σ.sign := by
  refine LinearMap.ext fun x => ?_
  change S.act P u (σ.sign x) = σ.sign (S.act P u x)
  rw [σ.sign_act P hu x, Parity.koszulSign_even_left, one_smul]

/-- **The sign operator of the localized module**: the extension of `σ` to `M[e⁻¹]`. -/
def _root_.VertexAlgebraTools.ModuleSign.loc (σ : ModuleSign S) : ModuleSign (locModule S hu P hnil) where
  sign := locAct _ ⟨σ.sign, mem_adNil_of_commute (σ.commute_sign hu P)⟩
  sign_sign w := by
    -- `σ² = 1` in `adNil e`, and the extension is multiplicative
    rw [← mul_apply_eq_comp, ← locAct_mul, show (⟨σ.sign, mem_adNil_of_commute (σ.commute_sign hu P)⟩ *
      ⟨σ.sign, mem_adNil_of_commute (σ.commute_sign hu P)⟩ : adNil (S.act P u)) = 1 from
        Subtype.ext (LinearMap.ext σ.sign_sign), locAct_one, one_apply_eq_self]
  sign_act n p a ha w := by
    -- `σ a₍ₙ₎ = (-1)^{|a|} a₍ₙ₎ σ` in `adNil e`
    change locAct _ _ (locAct _ (actAdNil S hu P hnil n a) w) =
      Parity.koszulSign R p Parity.odd • locAct _ (actAdNil S hu P hnil n a) (locAct _ _ w)
    rw [← mul_apply_eq_comp, ← locAct_mul, ← mul_apply_eq_comp, ← locAct_mul, ← LinearMap.smul_apply, ← map_smul]
    congr 2
    exact Subtype.ext (LinearMap.ext fun v => σ.sign_act n ha v)

/-- **The sign operator of the twist**: the operator induced by the extension of `σ` on `T_e(M)`. -/
def _root_.VertexAlgebraTools.ModuleSign.twist (σ : ModuleSign S) : ModuleSign (twistModule S hu P hnil) where
  sign := twAct _ ⟨σ.sign, mem_adNil_of_commute (σ.commute_sign hu P)⟩
  sign_sign z := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact congrArg Submodule.Quotient.mk ((σ.loc hu P hnil).sign_sign w)
  sign_act n p a ha z := by
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    exact (congrArg Submodule.Quotient.mk ((σ.loc hu P hnil).sign_act n ha w)).trans
      (Submodule.Quotient.mk_smul _ _ _)

end VertexAlgebraTools.ModeLocalization

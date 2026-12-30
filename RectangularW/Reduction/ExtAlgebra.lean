module

public import RectangularW.Reduction.Hat
public import VertexAlgebraTools.LeadingTerms.Degrees

import RectangularW.Reduction.HatCharge
import RectangularW.Reduction.HatLie
import VertexAlgebraTools.OperatorProducts.Injectivity

/-!
# The subcomplex of the hatted currents and the ghosts `c`

Let `C = V^Ψ(𝔤) ⊗ ghosts(𝔪)` be the BRST complex of the Drinfeld–Sokolov reduction (`RectComplex p L Ψ`). The hatted
currents `Ê_x`, `x ∈ 𝔭`, and the ghosts `c^a`, `a ∈ 𝔪`, generate a subalgebra `C₋` of `C`.

* `ExtAlgebra p L Ψ` is the universal vertex superalgebra with the operator products of these fields, and `extToComplex`
  is the homomorphism from this algebra to `C` with the image `C₋`. It is injective, and this is proved in the file
  `RectangularW.Reduction.Elimination`. The generators are `extE r s` for `Ê_rs` and `extC r s` for `c^{rs}`.
* `ext_lin_support`: the generators that occur in the operator products of two generators. The number of ghosts is
  additive, and so is the degree, if one counts the ghost `c^a` with the degree `-deg a`.
* `extRank L I`: the rank of a generator of the conformal weight `h` is `2h - 1`. So `Ê_rs` has the rank
  `2(col r - col s) + 1`, and `c^{rs}` has the rank `2(col s - col r) - 1`. This is a rank in the sense of `IsRank` for
  the algebra of the hatted currents and the ghosts (`extOPE_isRank`), and also for the affine algebra of `𝔭`, whose
  generators are the hatted currents alone (`extRank_inl_isRank`).
* `extGhost p L Ψ m`: the space of the vectors with `m` ghosts `c`. The algebra is the sum of these spaces
  (`iSup_extGhost`). The number of ghosts corresponds to the ghost number in the complex `C` (`num_extToComplex`).
* `negToExt` is the homomorphism from the affine algebra `NegAlgebra p L Ψ` of `𝔭` to `ExtAlgebra p L Ψ` that maps the
  generators to the hatted currents. Its image consists of the vectors without ghosts (`range_negToExt`), and it is
  injective (`negToExt_injective`).
* `Q_extToComplex_mem`: the subalgebra `C₋` is stable under the BRST operator, because the images of its generators
  belong to it (`Q_hat`, `Q_ghostC`).

All statements hold for every level `Ψ`. The injectivity of `negToExt` and the statement on the BRST operator are proved
over a field that contains `ℚ`, and the other statements over every commutative `ℚ`-algebra.
-/

@[expose] public section

noncomputable section

namespace RectangularW.Reduction

open VertexAlgebraTools VertexSuperAlgebra LinearOPE

/-! ### The rank -/

section Rank

variable {I : Type*}

/-- **The rank of a generator** of the conformal weight `h` is `2h - 1`. The hatted current `Ê_x` has the weight
`1 - deg x`, and the ghost `c^a` has the weight `deg a`. -/
def extRank (L : ℕ) (I : Type*) : Neg L I ⊕ Pos L I → ℕ :=
  Sum.elim (fun x => 2 * ((x.1.1.1 : ℕ) - (x.1.2.1 : ℕ)) + 1) fun a => 2 * ((a.1.2.1 : ℕ) - (a.1.1.1 : ℕ)) - 1

/-- The rank of the hatted current `Ê_x` is `1 - 2 deg x`. -/
theorem extRank_inl {L : ℕ} (x : Neg L I) : (extRank L I (.inl x) : ℤ) = 1 - 2 * deg x.1 := by
  have h := x.2
  change ((2 * ((x.1.1.1 : ℕ) - (x.1.2.1 : ℕ)) + 1 : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

/-- The rank of the ghost `c^a` is `2 deg a - 1`. -/
theorem extRank_inr {L : ℕ} (a : Pos L I) : (extRank L I (.inr a) : ℤ) = 2 * deg a.1 - 1 := by
  have h := a.2
  change ((2 * ((a.1.2.1 : ℕ) - (a.1.1.1 : ℕ)) - 1 : ℕ) : ℤ) = _
  unfold deg at h ⊢
  omega

end Rank

variable {I : Type*} [Fintype I] [DecidableEq I] {𝕜 : Type*}

section Ring

variable [CommRing 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- **The generators in the operator products.** The products of two hatted currents `Ê_x`, `Ê_y` contain only hatted
currents `Ê_z` with `deg z = deg x + deg y`, and the products of a hatted current `Ê_x` and a ghost `c^a` contain only
ghosts `c^i` with `deg a = deg x + deg i`. The products of two ghosts are regular. -/
theorem ext_lin_support {a b c : Neg L I ⊕ Pos L I} (hc : c ∈ ((extOPE p L Ψ).lin a b).support) :
    (∃ x y z : Neg L I, a = .inl x ∧ b = .inl y ∧ c = .inl z ∧ deg z.1 = deg x.1 + deg y.1) ∨
      ∃ (x : Neg L I) (d i : Pos L I), (a = .inl x ∧ b = .inr d ∨ a = .inr d ∧ b = .inl x) ∧ c = .inr i ∧
        deg d.1 = deg x.1 + deg i.1 := by
  classical
  have h := Finsupp.mem_support_iff.mp hc
  rcases a with x | a <;> rcases b with y | b
  · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hc)
    have h1 := Finsupp.mem_support_iff.mp hz
    change glBracket (R := 𝕜) (rowParity p L) x.1 y.1 z.1 ≠ 0 at h1
    exact Or.inl ⟨x, y, z, rfl, rfl, rfl, deg_of_mem_support p (Finsupp.mem_support_iff.mpr h1)⟩
  · rcases c with z | i
    · exact absurd rfl h
    · refine Or.inr ⟨x, b, i, Or.inl ⟨rfl, rfl⟩, rfl, deg_of_ne_zero (𝕜 := 𝕜) p fun h0 => h ?_⟩
      exact (congrArg (fun z => -(_ * z)) h0).trans (by rw [mul_zero, neg_zero])
  · rcases c with z | i
    · exact absurd rfl h
    · exact Or.inr ⟨y, a, i, Or.inr ⟨rfl, rfl⟩, rfl, deg_of_ne_zero (𝕜 := 𝕜) p fun h0 => h
        ((congrArg (_ * ·) h0).trans (mul_zero _))⟩
  · exact absurd rfl h

/-- **The ranks of the generators** are compatible with the operator products. -/
theorem extOPE_isRank : IsRank (extOPE p L Ψ) (extRank L I) where
  lin a b c hc := by
    rcases ext_lin_support p L Ψ hc with ⟨x, y, z, rfl, rfl, rfl, h⟩ | ⟨x, d, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, h⟩
    · have h2 := extRank_inl x
      have h3 := extRank_inl y
      have h4 := extRank_inl z
      omega
    all_goals
      have h2 := extRank_inl x
      have h3 := extRank_inr d
      have h4 := extRank_inr i
      omega
  const a b _ := by
    rcases a with x | a
    · exact Nat.add_pos_left (Nat.succ_pos _) _
    · have h := extRank_inr a
      have := a.2
      omega

/-- The ranks of the hatted currents are compatible with the operator products of the affine algebra of `𝔭`. -/
theorem extRank_inl_isRank : IsRank (negOPE p L Ψ) fun x => extRank L I (.inl x) where
  lin x y z hz := (extOPE_isRank p L Ψ).lin (.inl x) (.inl y) (.inl z) <| Finsupp.mem_support_iff.mpr <|
    (Finsupp.mapDomain_apply_of_injective Sum.inl_injective _ z).trans_ne (Finsupp.mem_support_iff.mp hz)
  const _ _ _ := Nat.add_pos_left (Nat.succ_pos _) _

/-- The number of ghosts in a generator: one for a ghost `c` and zero for a hatted current. -/
def ghostDeg (L : ℕ) (I : Type*) : Neg L I ⊕ Pos L I → ℤ := Sum.elim (fun _ => 0) fun _ => 1

/-- The number of ghosts is compatible with the operator products. -/
theorem ghostDeg_isDegree : ModeAlg.IsDegree 𝕜 (extOPE p L Ψ) fun a _ => ((ghostDeg L I a : ℤ) : 𝕜) where
  lin a b c m n hc := by
    rcases ext_lin_support p L Ψ hc with ⟨x, y, z, rfl, rfl, rfl, -⟩ | ⟨x, a, i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, rfl, -⟩ <;>
      simp [ghostDeg]
  const a b m n := by
    rcases a with x | a <;> rcases b with y | b
    · simp [ghostDeg]
    all_goals simp [LinearOPE.const, extOPE]

variable [Algebra ℚ 𝕜]

/-- **The algebra of the hatted currents of `𝔭` and the ghosts `c`**: the universal vertex superalgebra with the
operator products `extOPE` of these fields. -/
abbrev ExtAlgebra : Type _ := (extOPE p L Ψ).Voa

/-- **The homomorphism to the BRST complex** that maps the generators to the hatted currents and to the ghosts `c`. -/
def extToComplex : VertexAlgHom 𝕜 (ExtAlgebra p L Ψ) (RectComplex p L Ψ) := (ext_hasOPE p L Ψ).lift

/-! ### The generators -/

/-- The hatted current `Ê_rs` in the algebra of the hatted currents and the ghosts, and zero if the degree of `E_rs` is
positive. -/
def extE (r s : Row L I) : ExtAlgebra p L Ψ :=
  if h : deg (r, s) ≤ 0 then Voa.gen (extOPE p L Ψ) (.inl ⟨(r, s), h⟩) else 0

/-- The ghost `c^{rs}` in the algebra of the hatted currents and the ghosts, and zero if the degree of `E_rs` is not
positive. -/
def extC (r s : Row L I) : ExtAlgebra p L Ψ :=
  if h : 0 < deg (r, s) then Voa.gen (extOPE p L Ψ) (.inr ⟨(r, s), h⟩) else 0

omit [Algebra ℚ 𝕜] in
/-- For a matrix unit in `𝔭` the vector `extE` is a generator. -/
theorem extE_eq (x : Neg L I) : extE p L Ψ x.1.1 x.1.2 = Voa.gen (extOPE p L Ψ) (.inl x) := dite_eq_left x.2

omit [Algebra ℚ 𝕜] in
/-- For a matrix unit in `𝔪` the vector `extC` is a generator. -/
theorem extC_eq (a : Pos L I) : extC p L Ψ a.1.1 a.1.2 = Voa.gen (extOPE p L Ψ) (.inr a) := dite_eq_left a.2

/-- The image of a hatted current in the complex. -/
theorem extToComplex_extE (r s : Row L I) : extToComplex p L Ψ (extE p L Ψ r s) = hatC p L Ψ r s := by
  unfold extE hatC
  split_ifs with h
  · exact (ext_hasOPE p L Ψ).lift_gen _
  · exact map_zero _

/-- The image of a ghost in the complex. -/
theorem extToComplex_extC (r s : Row L I) : extToComplex p L Ψ (extC p L Ψ r s) = ghostC p L Ψ r s := by
  unfold extC ghostC
  split_ifs with h
  · exact (ext_hasOPE p L Ψ).lift_gen _
  · exact map_zero _

/-! ### Ghost numbers -/

/-- **The vectors with `m` ghosts `c`**: the combinations of words in creation operators with `m` letters `c`. For
`m < 0` this space is zero (`extGhost_eq_bot`). -/
abbrev extGhost (m : ℤ) : Submodule 𝕜 (ExtAlgebra p L Ψ) := degSpan (extOPE p L Ψ) (ghostDeg L I) m

/-- **The homomorphism to the complex preserves the ghost number**: the operator of the ghost number on the complex
corresponds to the operator that counts the letters `c` of a word. -/
theorem num_extToComplex (v : ExtAlgebra p L Ψ) : (rectGhosts p L Ψ).num (extToComplex p L Ψ v) =
    extToComplex p L Ψ (degOp (δ := fun a _ => ghostDeg L I a) (ghostDeg_isDegree p L Ψ) v) := by
  set N : Module.End 𝕜 (ExtAlgebra p L Ψ) := degOp (δ := fun a _ => ghostDeg L I a) (ghostDeg_isDegree p L Ψ) with hN
  refine Voa.linearMap_ext (f := (rectGhosts p L Ψ).num ∘ₗ (extToComplex p L Ψ).toLinearMap)
    (g := (extToComplex p L Ψ).toLinearMap ∘ₗ N) ?_ (fun a m v _ hv => ?_) v
  · change (rectGhosts p L Ψ).num (extToComplex p L Ψ (vac (𝕜 := 𝕜))) = extToComplex p L Ψ (N (Voa.vac _))
    rw [VertexAlgHom.map_vac, GhostFields.num_vac, hN, degOp_vac, map_zero]
  · change (rectGhosts p L Ψ).num (extToComplex p L Ψ v) = extToComplex p L Ψ (N v) at hv
    change (rectGhosts p L Ψ).num (extToComplex p L Ψ (Voa.op _ a m v)) = extToComplex p L Ψ (N (Voa.op _ a m v))
    have ha : (rectGhosts p L Ψ).num (extToComplex p L Ψ (Voa.gen _ a)) =
        ((ghostDeg L I a : ℤ) : 𝕜) • extToComplex p L Ψ (Voa.gen _ a) := by
      rw [show extToComplex p L Ψ (Voa.gen _ a) = _ from (ext_hasOPE p L Ψ).lift_gen a]
      rcases a with x | a
      · exact ((rectData p L Ψ).num_hat x.1).trans (by simp [ghostDeg])
      · exact ((rectGhosts p L Ψ).num_c a).trans (by simp [ghostDeg])
    rw [hN, degOp_op, ← hN, map_add, map_smul, ← Voa.prod_gen, ← Voa.prod_gen, VertexAlgHom.map_prod,
      VertexAlgHom.map_prod, GhostFields.num_prod, ha, hv, map_smul, LinearMap.smul_apply]

omit [Algebra ℚ 𝕜] in
/-- There are no vectors with a negative number of ghosts. -/
theorem extGhost_eq_bot {m : ℤ} (hm : m < 0) : extGhost p L Ψ m = ⊥ := by
  refine Submodule.span_eq_bot.mpr ?_
  rintro _ ⟨l, -, rfl, -⟩
  refine absurd (List.sum_nonneg fun x hx => ?_) (not_le.mpr hm)
  obtain ⟨⟨y | a, k⟩, -, rfl⟩ := List.mem_map.mp hx
  · exact le_rfl
  · exact zero_le_one

omit [Algebra ℚ 𝕜] in
/-- The algebra of the hatted currents and the ghosts `c` is the sum of the subspaces of the ghost numbers. -/
theorem iSup_extGhost : ⨆ m, extGhost p L Ψ m = ⊤ := by
  rw [eq_top_iff, ← Voa.span_word (extOPE p L Ψ), Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Submodule.mem_iSup_of_mem _ (Submodule.subset_span ⟨l, hl, rfl, rfl⟩)

/-! ### The affine algebra of `𝔭` -/

/-- **The homomorphism from the affine algebra of `𝔭`** to the algebra of the hatted currents and the ghosts `c`. It
maps the generators to the hatted currents. -/
def negToExt : VertexAlgHom 𝕜 (NegAlgebra p L Ψ) (ExtAlgebra p L Ψ) :=
  ((gen_hasOPE (extOPE p L Ψ)).restrict_of .inl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl :
    HasOPE (negOPE p L Ψ) fun x => Voa.gen (extOPE p L Ψ) (.inl x)).lift

/-- The image of a generator is the hatted current. -/
theorem negToExt_gen (x : Neg L I) : negToExt p L Ψ (Voa.gen _ x) = Voa.gen _ (.inl x) := HasOPE.lift_gen _ x

/-- **The affine algebra of `𝔭` consists of the vectors without ghosts `c`.** -/
theorem range_negToExt : LinearMap.range (negToExt p L Ψ).toLinearMap = extGhost p L Ψ 0 := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [LinearMap.range_eq_map, Submodule.map_le_iff_le_comap, top_le_iff]
    refine Voa.eq_top_of_creation_mem _ ?_ fun x m v hm hv => ?_
    · change negToExt p L Ψ (vac (𝕜 := 𝕜)) ∈ extGhost p L Ψ 0
      rw [VertexAlgHom.map_vac]
      exact vac_mem_degSpan
    · change negToExt p L Ψ (Voa.op _ x m v) ∈ extGhost p L Ψ 0
      rw [Voa.hom_op (negToExt_gen p L Ψ)]
      exact creation_mem_degSpan (g := ghostDeg L I) (.inl x) hm hv
  · -- a word without letters `c` is the image of a word
    rintro _ ⟨l, hl, h, rfl⟩
    induction l with
    | nil => exact ⟨vac (𝕜 := 𝕜), (negToExt p L Ψ).map_vac⟩
    | cons x l ih =>
      have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (List.mem_cons_of_mem _ hy)
      obtain ⟨x | a, m⟩ := x
      · obtain ⟨v, hv⟩ := ih hl' ((zero_add _).symm.trans h)
        exact ⟨Voa.op _ x m v, (Voa.hom_op (negToExt_gen p L Ψ) x m v).trans (congrArg _ hv)⟩
      · have h1 : 1 + (l.map fun x => ghostDeg L I x.1).sum = 0 := h
        have h2 : Voa.word _ l ∈ extGhost p L Ψ (-1) := Submodule.subset_span ⟨l, hl', by omega, rfl⟩
        rw [extGhost_eq_bot p L Ψ (by norm_num)] at h2
        rw [Voa.word_cons, (Submodule.mem_bot 𝕜).mp h2, map_zero]
        exact zero_mem _

/-- The homomorphism from the affine algebra of `𝔭` to the complex factors through the algebra of the hatted currents
and the ghosts `c`. -/
theorem toComplex_eq (v : NegAlgebra p L Ψ) : toComplex p L Ψ v = extToComplex p L Ψ (negToExt p L Ψ v) := by
  have h : toComplex p L Ψ = (extToComplex p L Ψ).comp (negToExt p L Ψ) := Voa.hom_ext fun x => by
    change _ = extToComplex p L Ψ (negToExt p L Ψ (Voa.gen _ x))
    rw [negToExt_gen, toComplex, extToComplex, HasOPE.lift_gen, HasOPE.lift_gen]
    rfl
  exact DFunLike.congr_fun h v

end Ring

section Field

variable [Field 𝕜] [Algebra ℚ 𝕜] (p : I → Parity) (L : ℕ) (Ψ : 𝕜)

/-- The homomorphism from the affine algebra of `𝔭` to the algebra of the hatted currents and the ghosts `c` is
injective, because it maps the generators to different generators. -/
theorem negToExt_injective : Function.Injective (negToExt p L Ψ) :=
  injective_of_gen (extOPE_isLie p L Ψ) (negOPE_isLie p L Ψ) (j := Sum.inl) Sum.inl_injective
    (negToExt_gen p L Ψ)

/-! ### The BRST operator -/

/-- The image `C₋` of the homomorphism to the complex. -/
private abbrev img : Submodule 𝕜 (RectComplex p L Ψ) := LinearMap.range (extToComplex p L Ψ).toLinearMap

private theorem prod_mem_img {u v : RectComplex p L Ψ} (hu : u ∈ img p L Ψ) (hv : v ∈ img p L Ψ) (m : ℤ) :
    prod (𝕜 := 𝕜) m u v ∈ img p L Ψ := by
  obtain ⟨u, rfl⟩ := hu
  obtain ⟨v, rfl⟩ := hv
  exact ⟨prod (𝕜 := 𝕜) m u v, (extToComplex p L Ψ).map_prod m u v⟩

/-- The BRST operator maps the generators to the subalgebra. -/
private theorem Q_gen_mem (a : Neg L I ⊕ Pos L I) :
    (rectMatter p L Ψ).Q (extToComplex p L Ψ (Voa.gen _ a)) ∈ img p L Ψ := by
  have hc : ∀ r s, ghostC p L Ψ r s ∈ img p L Ψ := fun r s => ⟨_, extToComplex_extC p L Ψ r s⟩
  have hE : ∀ r s, hatC p L Ψ r s ∈ img p L Ψ := fun r s => ⟨_, extToComplex_extE p L Ψ r s⟩
  have hT : ∀ r s, T (𝕜 := 𝕜) (ghostC p L Ψ r s) ∈ img p L Ψ := fun r s =>
    ⟨T (𝕜 := 𝕜) (extC p L Ψ r s), ((extToComplex p L Ψ).map_T _).trans (congrArg _ (extToComplex_extC p L Ψ r s))⟩
  rcases a with ⟨⟨r, s⟩, h⟩ | a
  · rw [show extToComplex p L Ψ (Voa.gen _ (.inl ⟨(r, s), h⟩)) = _ from (ext_hasOPE p L Ψ).lift_gen _]
    refine (Q_hat p L Ψ h).symm ▸ ?_
    exact sub_mem (add_mem (add_mem (sub_mem
        (sum_mem fun t _ => prod_mem_img p L Ψ (hc _ _) (hE _ _) _)
        (sum_mem fun u _ => Submodule.smul_mem _ _ (prod_mem_img p L Ψ (hc _ _) (hE _ _) _)))
      (Submodule.smul_mem _ _ (hT _ _))) (Submodule.smul_mem _ _ (sum_mem fun t _ => Submodule.smul_mem _ _ (hc _ _))))
      (sum_mem fun t _ => Submodule.smul_mem _ _ (hc _ _))
  · rw [← extC_eq, extToComplex_extC, Q_ghostC]
    exact neg_mem (sum_mem fun t _ => Submodule.smul_mem _ _ (prod_mem_img p L Ψ (hc _ _) (hc _ _) _))

/-- **The subalgebra of the hatted currents and the ghosts `c` is a subcomplex.** -/
theorem Q_extToComplex_mem (v : ExtAlgebra p L Ψ) :
    (rectMatter p L Ψ).Q (extToComplex p L Ψ v) ∈ LinearMap.range (extToComplex p L Ψ).toLinearMap := by
  have hS : (img p L Ψ).comap ((rectMatter p L Ψ).Q ∘ₗ (extToComplex p L Ψ).toLinearMap) = ⊤ := by
    refine Voa.eq_top_of_mem _ ?_ fun a m v hv => ?_
    · change (rectMatter p L Ψ).Q (extToComplex p L Ψ (vac (𝕜 := 𝕜))) ∈ img p L Ψ
      rw [VertexAlgHom.map_vac, show (rectMatter p L Ψ).Q (vac (𝕜 := 𝕜)) = 0 from prod_vac_nonneg 0 _ le_rfl]
      exact zero_mem _
    · change (rectMatter p L Ψ).Q (extToComplex p L Ψ v) ∈ img p L Ψ at hv
      change (rectMatter p L Ψ).Q (extToComplex p L Ψ (Voa.op _ a m v)) ∈ img p L Ψ
      rw [← Voa.prod_gen, VertexAlgHom.map_prod, MatterCurrents.Q, prod_zero_deriv (𝕜 := 𝕜) _ m
        (rectMatter p L Ψ).q_par (by rw [← VertexAlgHom.map_proj, Voa.gen_homog] : proj (𝕜 := 𝕜) _ _ = _)]
      exact add_mem (prod_mem_img p L Ψ (Q_gen_mem p L Ψ a) ⟨v, rfl⟩ m)
        (Submodule.smul_mem _ _ (prod_mem_img p L Ψ ⟨_, rfl⟩ hv m))
  exact (hS ▸ Submodule.mem_top :
    v ∈ (img p L Ψ).comap ((rectMatter p L Ψ).Q ∘ₗ (extToComplex p L Ψ).toLinearMap))

end Field

end RectangularW.Reduction

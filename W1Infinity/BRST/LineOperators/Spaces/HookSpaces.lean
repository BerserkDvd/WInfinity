module

public import W1Infinity.BRST.Hook.ComplexRank
public import W1Infinity.BRST.Hook.InnerCurrents
public import W1Infinity.BRST.Hook.Reduction
public import W1Infinity.BRST.Hook.Structure
public import W1Infinity.BRST.Weyl.LettersElimination
public import W1Infinity.BRST.LineOperators.Spaces.HomSpace
public import W1Infinity.BRST.Weyl.WeylModules

/-!
# The line spaces for `N = M + n`

Let `p` be the parities of the indices `I` of `𝔤𝔩(M|L)`, let `n ≥ 1`, and let `ρ` be a representation of `𝔤𝔩(M+n|L)`
with a weight basis. For a finite basis the Drinfeld–Sokolov reduction of the Weyl module `V^Ψ_ρ` is described by the
closed vectors in a module of the affine algebra of `𝔭`, the algebra of the hatted currents `Ê_rs` with `col r ≥ col s`.
This file defines this module and its multiplicity spaces.

* `negRep`, `NegExt q Ψ ρ`: the affine algebra of `𝔭` with the basis vectors of `ρ` as additional letters, and
  `negIncl`, the homomorphism from the affine algebra of `𝔭`.
* `complexRep`, `ComplexExt q Ψ ρ`: the BRST complex `V^Ψ(𝔤𝔩(M+n|L)) ⊗ ghosts(𝔪)` with these letters, `complexIncl`, the
  homomorphism from the BRST complex, and `complexExtQ`, the BRST operator. The ghosts act on the letters by zero
  (`LetterRep.sumZero`).
* `toComplexExt`: the homomorphism from `NegExt` to `ComplexExt` that maps the generators to the hatted currents and the
  letters to the letters.
* `closedWeyl q Ψ ρ`: **the closed vectors of the Weyl module** of `𝔭`, that is the vectors `v` of the Weyl module with
  `Qv = 0` in the complex. If the basis of `ρ` is finite, this space is isomorphic to the Drinfeld–Sokolov reduction of
  `V^Ψ_ρ`, the cohomology of `V^Ψ_ρ ⊗ ghosts(𝔪)` in the ghost number zero (`closedWeylClass_bijective` in `HookWeyl`).
* `hookExtCurrents`: the currents of `𝔤𝔩(M|L)` of the level `Ψ - 1`.
* `hookLine q Ψ ρ σ`: **the line space** `Hom_{𝔤[t]}(σ, closedWeyl)` for a representation `σ` of `𝔤𝔩(M|L)`.
* `hookLineAct`: if the basis of `σ` is finite, the coset `hookCoset p q Ψ` acts on the line space. For irrational `Ψ`
  the coset is a quotient of `W_{1+∞}` (`exists_hook_hom` for the index sets `{0, …, k-1}`, and `exists_hookHom` in
  `HookRelabel` for all finite index sets). So the line space is a module over `W_{1+∞}`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE

/-- **Letters for the first factor**: a representation for `D₁` as a representation for `D₁.sum D₂`, where the fields of
`D₂` act by zero. -/
def LinearOPE.LetterRep.sumZero {R G₁ G₂ J : Type*} [CommRing R] {D₁ : LinearOPE R G₁} (ρ : LetterRep D₁ J)
    (D₂ : LinearOPE R G₂) : LetterRep (D₁.sum D₂) J where
  par := ρ.par
  act := Sum.elim ρ.act fun _ _ => 0
  act_par := by
    rintro (x | a) j i h
    · exact ρ.act_par x j i h
    · exact absurd h (Finset.notMem_empty _)
  act_lin := by
    rintro (x | a) (y | b) j
    · exact (Finsupp.linearCombination_mapDomain R _ _).trans (ρ.act_lin x y j)
    · change Finsupp.linearCombination R _ (0 : _ →₀ R) = Finsupp.linearCombination R _ 0 -
        _ • Finsupp.linearCombination R (fun _ => 0) _
      simp [Finsupp.linearCombination_apply]
    · change Finsupp.linearCombination R _ (0 : _ →₀ R) = Finsupp.linearCombination R (fun _ => 0) _ -
        _ • Finsupp.linearCombination R _ 0
      simp [Finsupp.linearCombination_apply]
    · refine (Finsupp.linearCombination_mapDomain R _ _).trans ?_
      change Finsupp.linearCombination R (fun _ => 0) _ = Finsupp.linearCombination R _ 0 -
        _ • Finsupp.linearCombination R _ 0
      simp [Finsupp.linearCombination_apply]

namespace Hook

open Cohomology (Currents stab inverseHom)
open Cohomology.GlSuper (glForm)

variable {K : Type*} [Field K] [Algebra ℚ K] {I J J' : Type*} [Fintype I] [DecidableEq I] {n : ℕ} {p : I → Parity}
  (q : Fin n) (Ψ : K) (ρ : GlRep K (rowParity (n := n) p) J)

/-! ### The letters -/

/-- The basis vectors of a representation of `𝔤𝔩(M+n|L)` as letters for the affine algebra of `𝔭`. The generator `Ê_x`,
`x ∈ 𝔭`, acts on them by the matrix unit `E_x`. -/
def negRep : LetterRep (negOPE p q Ψ) J where
  par := ρ.par
  act x := ρ.act x.1
  act_par x j i h := ρ.act_par x.1 j i h
  act_lin x y j := by
    refine (linComb_negOPE p q Ψ x y fun z => ρ.act z j).trans ?_
    rw [← linComb_glBracket (rowParity (n := n) p) x.1 y.1 fun z => ρ.act z j]
    exact ρ.act_lin x.1 y.1 j

/-- The basis vectors of a representation of `𝔤𝔩(M+n|L)` as letters for the BRST complex. The currents `E_x` act on them
by the representation, and the ghosts by zero. -/
def complexRep : LetterRep (complexOPE p q Ψ) J :=
  (ρ.letters (Ψ - sdim K (rowParity (n := n) p)) 1).sumZero (pairOPE K (posLie K p q).ghostPar)

/-- **The affine algebra of `𝔭` with the letters of `ρ`.** -/
abbrev NegExt : Type _ := ((negOPE p q Ψ).extend (negRep q Ψ ρ)).Voa

/-- **The BRST complex with the letters of `ρ`.** -/
abbrev ComplexExt : Type _ := ((complexOPE p q Ψ).extend (complexRep q Ψ ρ)).Voa

/-- The homomorphism from the affine algebra of `𝔭` to the algebra with letters. -/
abbrev negIncl : VertexAlgHom K (NegAlgebra p q Ψ) (NegExt q Ψ ρ) := extendHom (negRep q Ψ ρ)

/-- A hatted current of degree `≤ 0` is a generator of the algebra with letters. -/
theorem negIncl_neg {r s : Row n I} (h : deg q (r, s) ≤ 0) :
    negIncl q Ψ ρ (neg p q Ψ r s) = Voa.gen _ (.inl ⟨(r, s), h⟩) := by
  rw [neg_eq_gen p q Ψ (z := (r, s)) h]
  exact extendHom_gen _ _

/-- A generator of the algebra with letters that is not a letter is a hatted current. -/
theorem gen_inl (x : Neg I q) : Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl x) =
    negIncl q Ψ ρ (neg p q Ψ x.1.1 x.1.2) := (negIncl_neg q Ψ ρ (r := x.1.1) (s := x.1.2) x.2).symm

/-- The homomorphism from the BRST complex to the complex with letters. -/
def complexIncl : VertexAlgHom K (HookComplex p q Ψ) (ComplexExt q Ψ ρ) :=
  (extendHom (complexRep q Ψ ρ)).comp (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ))

/-- **The BRST operator** on the complex with letters: the zero mode of the BRST vector. -/
def complexExtQ : Module.End K (ComplexExt q Ψ ρ) := prod (𝕜 := K) 0 (complexIncl q Ψ ρ (hookMatter p q Ψ).q)

/-! ### The homomorphism to the complex -/

/-- The homomorphism to the complex with letters maps the current `E_x` to the generator `E_x`. -/
theorem complexIncl_hookCurr (x : Row n I × Row n I) :
    complexIncl q Ψ ρ (hookCurr p q Ψ x) = Voa.gen _ (.inl (.inl x)) := by
  have h : hookCurr p q Ψ x = complexHom p q Ψ (Voa.gen _ (.inl x)) := (toTensor_inl _ _ x).symm
  change extendHom _ (inverseHom (complexHom p q Ψ) _ (hookCurr p q Ψ x)) = _
  rw [h, Cohomology.inverseHom_apply, extendHom_gen]

/-- The homomorphism to the complex with letters maps the ghosts to the generators. -/
theorem complexIncl_ghost (a : Pos I q ⊕ Pos I q) :
    complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ a) = Voa.gen _ (.inl (.inr a)) := by
  have h : (hookGhosts p q Ψ).φ a = complexHom p q Ψ (Voa.gen _ (.inr a)) := (toTensor_inr _ _ a).symm
  change extendHom _ (inverseHom (complexHom p q Ψ) _ ((hookGhosts p q Ψ).φ a)) = _
  rw [h, Cohomology.inverseHom_apply, extendHom_gen]

/-- The letters commute with the products of two ghosts. -/
private theorem ghosts_letterVec (i i' : Pos I q) (j : J) (k : ℕ) :
    prod (𝕜 := K) (k : ℤ) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E i' i)) (letterVec (complexRep q Ψ ρ) j) = 0 := by
  have hE := gen_hasOPE ((complexOPE p q Ψ).extend (complexRep q Ψ ρ))
  have hc : ∀ a, complexIncl q Ψ ρ ((hookGhosts p q Ψ).φ a) ∈ (commutant K fun j => hE.homog (.inr j)).carrier :=
    fun a => mem_commutant.mpr fun i m => by
      rw [complexIncl_ghost]
      rcases m with _ | _ | m
      · refine (hE.zero (.inr i) (.inl (.inr a))).trans ?_
        rw [extend_lin_inr_inl]
        change Finsupp.linearCombination K _ (-_ • (0 : J →₀ K).mapDomain _) + (0 : K) • _ = 0
        rw [Finsupp.mapDomain_zero, smul_zero, map_zero, zero_smul, add_zero]
      · exact (hE.one (.inr i) (.inl (.inr a))).trans (zero_smul K _)
      · exact hE.ge_two _ _ _ (by omega)
  have h : complexIncl q Ψ ρ ((hookGhosts p q Ψ).E i' i) ∈ (commutant K fun j => hE.homog (.inr j)).carrier := by
    rw [Cohomology.GhostFields.E, VertexAlgHom.map_prod]
    exact (commutant K fun j => hE.homog (.inr j)).prod_mem' (-1) (hc (.inr i')) (hc (.inl i))
  have hg := congrArg (complexIncl q Ψ ρ) ((hookGhosts p q Ψ).E_par i' i)
  rw [VertexAlgHom.map_proj] at hg
  exact prod_nonneg_symm (hE.homog (.inr j)) hg (mem_commutant.mp h j) k

/-- The modes `Ê_x₍ₘ₎`, `m ≥ 0`, of the hatted currents act on the letters as the modes of the currents `E_x`, because
the ghosts commute with the letters. -/
theorem hat_letterVec (x : Row n I × Row n I) (j : J) (k : ℕ) :
    prod (𝕜 := K) (k : ℤ) (complexIncl q Ψ ρ (hat p q Ψ x)) (letterVec (complexRep q Ψ ρ) j) =
      Voa.op _ (.inl (.inl x)) k (letterVec (complexRep q Ψ ρ) j) := by
  have h : ∀ i j', prod (𝕜 := K) (k : ℤ) (complexIncl q Ψ ρ ((hookGhosts p q Ψ).E j' i))
      (letterVec (complexRep q Ψ ρ) j) = 0 := fun i j' => ghosts_letterVec q Ψ ρ i j' j k
  rw [hat]
  simp only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, h, smul_zero,
    Finset.sum_const_zero, add_zero]
  rw [complexIncl_hookCurr, Voa.prod_gen]

/-- The homomorphism from the affine algebra of `𝔭` to the vertex superalgebra of the generators of the complex. -/
def toComplexGen : VertexAlgHom K (negOPE p q Ψ).Voa (complexOPE p q Ψ).Voa :=
  (inverseHom (complexHom p q Ψ) (complexHom_bijective p q Ψ)).comp (toComplex p q Ψ)

/-- The image of a generator of the affine algebra of `𝔭` in the complex with letters is a hatted current. -/
private theorem extendHom_toComplexGen (x : Neg I q) : extendHom (complexRep q Ψ ρ) (toComplexGen q Ψ (Voa.gen _ x)) =
    complexIncl q Ψ ρ (hat p q Ψ x.1) :=
  congrArg (complexIncl q Ψ ρ) ((hat_hasOPE p q Ψ).lift_gen x)

/-- The hatted currents `Ê_x`, `x ∈ 𝔭`, and the letters in the complex have the operator products of the affine algebra
of `𝔭` with letters. -/
theorem toComplexExt_hasOPE :
    HasOPE ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (letterFam (complexRep q Ψ ρ) (toComplexGen (p := p) q Ψ)) := by
  refine letterFam_hasOPE (ρ := complexRep q Ψ ρ) (ρ₁ := negRep q Ψ ρ) (f := toComplexGen q Ψ) rfl (fun x j => ?_)
    fun x j k hk => ?_
  · rw [extendHom_toComplexGen]
    exact (hat_letterVec q Ψ ρ x.1 j 0).trans (op_letterVec_zero (complexRep q Ψ ρ) (Sum.inl x.1) j)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ k)
    rw [extendHom_toComplexGen]
    exact (hat_letterVec q Ψ ρ x.1 j m).trans (op_letterVec_pos (complexRep q Ψ ρ) (Sum.inl x.1) j hk)

/-- **The homomorphism to the complex with letters**: it maps the generators of the affine algebra of `𝔭` to the hatted
currents and the letters to the letters. -/
def toComplexExt : VertexAlgHom K (NegExt q Ψ ρ) (ComplexExt q Ψ ρ) := (toComplexExt_hasOPE q Ψ ρ).lift

/-- The homomorphism from the affine algebra of `𝔭` with letters to the complex with letters is the identity on the
letters. -/
theorem toComplexExt_letterMap (u : J →₀ K) :
    toComplexExt q Ψ ρ (letterMap (negRep q Ψ ρ) u) = letterMap (complexRep q Ψ ρ) u :=
  letterLift_letterMap (toComplexExt_hasOPE q Ψ ρ) u

/-! ### The line space -/

/-- **The closed vectors of the Weyl module** of `𝔭`: the elements `v` of the Weyl module with `Qv = 0` in the complex.
-/
def closedWeyl : Submodule K (NegExt q Ψ ρ) :=
  weyl (negRep q Ψ ρ) ⊓ LinearMap.ker (complexExtQ q Ψ ρ ∘ₗ (toComplexExt q Ψ ρ).toLinearMap)

/-- The currents of `𝔤𝔩(M|L)` in the affine algebra of `𝔭` with letters. Their level is `Ψ - 1`. -/
def hookExtCurrents : Currents (glForm K p (Ψ - 1 - sdim K p) 1) (NegExt q Ψ ρ) :=
  (innerCurrents p q Ψ).map (negIncl q Ψ ρ)

variable {q Ψ ρ} in
/-- The currents of `𝔤𝔩(M|L)` are generators of the affine algebra of `𝔭` with letters. -/
theorem hookExtCurrents_X (x : I × I) : (hookExtCurrents q Ψ ρ).X x =
    Voa.gen ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) :=
  negIncl_neg q Ψ ρ (r := .inr x.1) (s := .inr x.2) (sub_self _).le

variable {q Ψ ρ} in
/-- The modes of the currents of `𝔤𝔩(M|L)` are modes of generators. -/
theorem hookExtCurrents_prod (x : I × I) (m : ℤ) (v : NegExt q Ψ ρ) :
    prod (𝕜 := K) m ((hookExtCurrents q Ψ ρ).X x) v =
      Voa.op ((negOPE p q Ψ).extend (negRep q Ψ ρ)) (.inl ⟨(.inr x.1, .inr x.2), (sub_self _).le⟩) m v := by
  rw [hookExtCurrents_X, Voa.prod_gen]

/-- **The line space for `N = M + n`** with the labels `ρ` and `σ`: the homomorphisms from the representation `σ` of
`𝔤𝔩(M|L)` to the closed vectors of the Weyl module of `ρ`. -/
abbrev hookLine (σ : GlRep K p J') : Submodule K (J' → NegExt q Ψ ρ) :=
  homSpace (hookExtCurrents q Ψ ρ) (closedWeyl q Ψ ρ) σ

/-! ### The action of the coset -/

/-- The BRST operator on the complex with letters extends the BRST operator of the complex. -/
theorem complexExtQ_complexIncl (u : HookComplex p q Ψ) :
    complexExtQ q Ψ ρ (complexIncl q Ψ ρ u) = complexIncl q Ψ ρ ((hookMatter p q Ψ).Q u) :=
  ((complexIncl q Ψ ρ).map_prod 0 _ u).symm

/-- The homomorphism to the complex with letters extends the homomorphism to the complex. -/
theorem toComplexExt_negIncl (v : NegAlgebra p q Ψ) :
    toComplexExt q Ψ ρ (negIncl q Ψ ρ v) = complexIncl q Ψ ρ (toComplex p q Ψ v) :=
  letterLift_extendHom (toComplexExt_hasOPE q Ψ ρ) v

/-- The modes of a closed vector of the affine algebra of `𝔭` preserve the closed vectors of the Weyl module. -/
theorem negIncl_mem_stab {c : NegAlgebra p q Ψ} (hc : c ∈ (hookClosed p q Ψ).carrier) :
    negIncl q Ψ ρ c ∈ stab (closedWeyl q Ψ ρ) := by
  have key : ∀ r, proj (𝕜 := K) r c ∈ (hookClosed p q Ψ).carrier → negIncl q Ψ ρ (proj (𝕜 := K) r c) ∈
      stab (closedWeyl q Ψ ρ) := fun r hr m v hv => by
    refine ⟨prod_mem_weyl _ _ m hv.1, ?_⟩
    have h1 : complexExtQ q Ψ ρ (toComplexExt q Ψ ρ v) = 0 := hv.2
    have h2 : complexExtQ q Ψ ρ (toComplexExt q Ψ ρ (negIncl q Ψ ρ (proj (𝕜 := K) r c))) = 0 := by
      rw [toComplexExt_negIncl, complexExtQ_complexIncl, (mem_hookClosed p q Ψ).mp hr, map_zero]
    change complexExtQ q Ψ ρ (toComplexExt q Ψ ρ (prod (𝕜 := K) m (negIncl q Ψ ρ (proj (𝕜 := K) r c)) v)) = 0
    rw [VertexAlgHom.map_prod, complexExtQ, prod_zero_deriv (𝕜 := K) _ m (p := Parity.odd) (q := r)]
    · rw [← complexExtQ, h1, h2, map_zero, map_zero, LinearMap.zero_apply, smul_zero, add_zero]
    · rw [← VertexAlgHom.map_proj, (hookMatter p q Ψ).q_par]
    · rw [← VertexAlgHom.map_proj, ← VertexAlgHom.map_proj, proj_self]
  rw [← proj_add (𝕜 := K) c, map_add]
  exact add_mem (key _ ((hookClosed p q Ψ).proj_mem' _ hc)) (key _ ((hookClosed p q Ψ).proj_mem' _ hc))

variable {q Ψ} {C : Type*} [AddCommGroup C] [Module K C] [VertexAlgebra K C]
  (f : VertexAlgHom K C (hookCoset p q Ψ).carrier) (σ : GlRep K p J')

/-- The images of the elements of the coset commute with the currents of `𝔤𝔩(M|L)`. -/
theorem negIncl_commute (c : C) (x : I × I) (m : ℕ) : prod (𝕜 := K) (m : ℤ) ((hookExtCurrents q Ψ ρ).X x)
    ((negIncl q Ψ ρ).comp ((hookCoset p q Ψ).valHom.comp f) c) = 0 := by
  change prod (𝕜 := K) (m : ℤ) (negIncl q Ψ ρ (innerCurr p q Ψ x)) (negIncl q Ψ ρ (f c).1) = 0
  rw [← VertexAlgHom.map_prod, mem_commutant.mp (f c).2.2 x m, map_zero]

/-- **The line space is a module over every even vertex algebra that maps to the coset** `hookCoset p q Ψ`, if the basis
of `σ` is finite. The modes act on every component of a homomorphism. -/
@[reducible] def hookLineAct [Finite J'] : VertexModule K C (hookLine q Ψ ρ σ) :=
  homModule σ ((negIncl q Ψ ρ).comp ((hookCoset p q Ψ).valHom.comp f)) (negIncl_commute ρ f)
    fun c => negIncl_mem_stab q Ψ ρ (f c).2.1

/-- The components of the image of a homomorphism under the action: the modes of the image of `c` in the coset act on
the vectors `Φ_j`. -/
theorem hookLineAct_act [Finite J'] (m : ℤ) (c : C) (Φ : hookLine q Ψ ρ σ) (j : J') :
    ((hookLineAct ρ f σ).act m c Φ).1 j = prod (𝕜 := K) m (negIncl q Ψ ρ (f c).1) (Φ.1 j) := rfl

end Hook

end W1Infinity.BRST

module

public import W1Infinity.BRST.Twisting.Towers

/-!
# The coinvariants of the twist of a free module

Let `X` be a module over a vertex superalgebra with a tower of twist data whose operators `e_j` commute. Let `G` be a
set of letters, modes `a₍ₘ₎` of fields (in the application the creation modes of the currents of `𝔤𝔩(M|L)`), and let
`Na ⊆ X` be the span of the vectors without letters of `G` (in the application the words in the letters of the abelian
ideal `𝔞` applied to the vectors `v_ω`). Suppose that `X` is free over the words in the letters of `G` on `Na`, that
`Na` is free over `K[e]` on vectors `y_i`, that a letter of `G` times a word is a combination of nonempty words with at
most one more letter, and that the letters of `G` and the `e_j` commute up to operators that do not raise the number of
letters of `G` (`IsCoinvFree`).

* `coinv_linearIndependent`, `coinv_span`: **coinvariants of a free module**: if the vectors `w (u, y)` form a basis and
  `C` is the span of those with `u ≠ u₀`, then the classes of the vectors `w (u₀, y)` form a basis of the quotient.
* `linearIndependent_of_unitriangular`, `span_of_unitriangular`: **a unitriangular change of a basis**: if
  `w i - b i` is a combination of the basis vectors `b j` of smaller degree, then `w` is a basis.
* `towerDiv_towerPow`: monomials `e^m` in the numerators of the vectors `e^{-k} x` of a tower.
* `IsCoinvFree.linearIndependent_ufirst`, `IsCoinvFree.span_ufirst`: **the basis of the tower**: in `T(X)` the vectors
  `u · (e^{-(k+1)} y_i)`, `u` a word in the letters of `G`, form a basis.
* `IsCoinvFree.towerCreationSpan_eq`: the span `𝔤̂T(X)` of the images of the letters of `G` (`towerCreationSpan`) is the
  span of the basis vectors with `u ≠ 1`.
* `IsCoinvFree.linearIndependent_coinv`, `IsCoinvFree.span_coinv`: **the coinvariants of the twist**: the classes of the
  vectors `e^{-(k+1)} y_i` form a basis of `T(X)/𝔤̂T(X)`.

*Proof.* Let `F_s` be the span of the vectors `u · v` with words `u` of at most `s` letters and `v ∈ Na`
(`wordFiltration`). The operators `e_j` and their monomials preserve `Na` and `F_s` and commute with the words up to
`F_{s-1}` (`IsFiltOp`), so the vectors `e^k (u · y_i)` are unitriangular against the basis `u · e^k y_i` and form a
basis of `X`; the tower has the basis `e^{-(k+1)}(u · y_i)` (`twistTowerBasis`). By the Ore formula along the tower a
letter `c` of `G` maps `e^{-k} x` to `e^{-k}(c x)` plus the vectors `e^{-k-I}((ad e)^I c)(x)`, `I ≠ 0`, and the iterated
commutators `(ad e)^I c` preserve `F_s` (`towerAd_act_mem`); the fractions with numerators in `F_s` are combinations of
the basis vectors with at most `s` letters (`towerDiv_towerPow`). By induction on the word,
`u · (e^{-K} y_i) - e^{-K}(u · y_i)` has fewer letters than `u`: a unitriangular change of the basis of the tower. The
relation `c · u = ∑ u'` with `u' ≠ 1` is an identity of operators on `X`; the extension of the operators to a twist is
multiplicative, so it holds on the tower (`wordOp_mem_span_twistTower`), and `𝔤̂T(X)` is the span of the basis vectors
with `u ≠ 1`. The first statement on coinvariants applies.
-/

@[expose] public section

noncomputable section

universe w

namespace W1Infinity.BRST.Twisting

open W1Infinity.VOA VertexSuperAlgebra
open W1Infinity.Algebra hiding invFact
open W1Infinity.BRST.Cohomology (VertexSuperModule)

/-! ### Linear algebra -/

section LinearAlgebra

variable {R T : Type*} [Field R] [AddCommGroup T] [Module R T]

/-- **Coinvariants of a free module: linear independence.** Let the vectors `w (u, y)` form a basis of `T`, and let `C`
be the span of the vectors with `u ≠ u₀`. Then the classes of the vectors `w (u₀, y)` in `T ⧸ C` are linearly
independent. -/
theorem coinv_linearIndependent {U Y : Type*} {w : U × Y → T} (u₀ : U) (hw : LinearIndependent R w)
    {C : Submodule R T} (hC : C = Submodule.span R (w '' {x | x.1 ≠ u₀})) :
    LinearIndependent R fun y => Submodule.Quotient.mk (p := C) (w (u₀, y)) := by
  subst hC
  -- the vectors `w (u₀, y)` and the vectors that span `C` are disjoint parts of a linearly independent family
  have hd : Disjoint (Submodule.span R (Set.range fun y => w (u₀, y)))
      (Submodule.span R (w '' {x | x.1 ≠ u₀})) := by
    refine (hw.disjoint_span_image (s := {x | x.1 = u₀}) (t := {x | x.1 ≠ u₀})
      (Set.disjoint_left.mpr fun x h₁ h₂ => h₂ h₁)).mono_left (Submodule.span_mono ?_)
    rintro _ ⟨y, rfl⟩
    exact ⟨(u₀, y), rfl, rfl⟩
  have h := (hw.comp (fun y => (u₀, y)) fun y y' h => (Prod.mk.inj h).2).map
    (f := (Submodule.span R (w '' {x | x.1 ≠ u₀})).mkQ) (by rwa [Submodule.ker_mkQ])
  exact h

/-- **Coinvariants of a free module: the classes span.** -/
theorem coinv_span {U Y : Type*} {w : U × Y → T} (u₀ : U) (hs : Submodule.span R (Set.range w) = ⊤)
    {C : Submodule R T} (hC : C = Submodule.span R (w '' {x | x.1 ≠ u₀})) :
    Submodule.span R (Set.range fun y => Submodule.Quotient.mk (p := C) (w (u₀, y))) = ⊤ := by
  rw [eq_top_iff]
  rintro z -
  obtain ⟨t, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  have ht : t ∈ Submodule.span R (Set.range w) := hs ▸ Submodule.mem_top
  -- the classes of the vectors `w x` with `x.1 ≠ u₀` vanish
  induction ht using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨u, y⟩, rfl⟩ := hx
    by_cases hu : u = u₀
    · subst hu
      exact Submodule.subset_span ⟨y, rfl⟩
    · rw [(Submodule.Quotient.mk_eq_zero _).mpr (hC ▸ Submodule.subset_span ⟨(u, y), hu, rfl⟩)]
      exact zero_mem _
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ a hx

/-- **A unitriangular change of a basis: linear independence.** Let `b` be linearly independent, and let `w i - b i` be
a combination of the vectors `b j` with `deg j < deg i`. Then `w` is linearly independent. -/
theorem linearIndependent_of_unitriangular {ι : Type*} {b w : ι → T} (deg : ι → ℕ) (hb : LinearIndependent R b)
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) : LinearIndependent R w := by
  classical
  -- the coordinates of `w i - b i` in the family `b`, supported on the smaller degrees
  choose l hl hlb using fun i => (Finsupp.mem_span_image_iff_linearCombination R).mp (hw i)
  rw [linearIndependent_iff']
  intro s g hg i hi
  by_contra hne
  -- an index of maximal degree with a nonzero coefficient
  obtain ⟨i₀, hi₀, hmax⟩ := (s.filter (g · ≠ 0)).exists_max_image deg ⟨i, Finset.mem_filter.mpr ⟨hi, hne⟩⟩
  have hgi₀ : g i₀ ≠ 0 := (Finset.mem_filter.mp hi₀).2
  -- the relation in the coordinates of `b`
  have key : Finsupp.linearCombination R b (∑ j ∈ s, g j • (Finsupp.single j 1 + l j)) =
      Finsupp.linearCombination R b 0 := by
    rw [map_zero, ← hg, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_add, hlb, Finsupp.linearCombination_single, one_smul, add_sub_cancel]
  have h0 := congrArg (fun f : _ →₀ R => f i₀) (hb key)
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.add_apply, Finsupp.coe_zero, Pi.zero_apply,
    smul_eq_mul] at h0
  rw [Finset.sum_eq_single i₀ (fun j hj hji => ?_) (fun h => absurd (Finset.mem_filter.mp hi₀).1 h)] at h0
  · -- the coefficient of `b i₀`
    have hl0 : l i₀ i₀ = 0 := by
      by_contra h
      exact lt_irrefl (deg i₀) ((Finsupp.mem_supported _ _).mp (hl i₀) (Finsupp.mem_support_iff.mpr h))
    rw [hl0, add_zero, Finsupp.single_eq_same, mul_one] at h0
    exact hgi₀ h0
  · by_cases hgj : g j = 0
    · rw [hgj, zero_mul]
    · have hdeg : deg j ≤ deg i₀ := hmax j (Finset.mem_filter.mpr ⟨hj, hgj⟩)
      have hl0 : l j i₀ = 0 := by
        by_contra h
        have : deg i₀ < deg j := (Finsupp.mem_supported _ _).mp (hl j) (Finsupp.mem_support_iff.mpr h)
        omega
      rw [hl0, add_zero, Finsupp.single_eq_of_ne hji.symm, mul_zero]

/-- **A unitriangular change of a basis, step by step**: if `w i - b i` is a combination of the vectors `b j` with
`deg j < deg i`, then `b i` is a combination of the vectors `w j` with `deg j ≤ deg i`. -/
theorem mem_span_of_unitriangular {ι : Type*} {b w : ι → T} (deg : ι → ℕ)
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) (i : ι) :
    b i ∈ Submodule.span R (w '' {j | deg j ≤ deg i}) := by
  induction h : deg i using Nat.strong_induction_on generalizing i with
  | _ d ih =>
    subst h
    have hsub : Submodule.span R (b '' {j | deg j < deg i}) ≤ Submodule.span R (w '' {j | deg j ≤ deg i}) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      refine Submodule.span_mono (Set.image_mono fun k hk => ?_) (ih (deg j) hj j rfl)
      exact (show deg k ≤ deg j from hk).trans hj.le
    rw [show b i = w i - (w i - b i) by abel]
    exact sub_mem (Submodule.subset_span ⟨i, show deg i ≤ deg i from le_rfl, rfl⟩) (hsub (hw i))

/-- **A unitriangular change of a basis: the vectors span.** -/
theorem span_of_unitriangular {ι : Type*} {b w : ι → T} (deg : ι → ℕ)
    (hs : Submodule.span R (Set.range b) = ⊤)
    (hw : ∀ i, w i - b i ∈ Submodule.span R (b '' {j | deg j < deg i})) : Submodule.span R (Set.range w) = ⊤ := by
  rw [eq_top_iff, ← hs, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact Submodule.span_mono (Set.image_subset_range _ _) (mem_span_of_unitriangular deg hw i)

end LinearAlgebra

/-! ### Words of modes on the tower -/

section Twist

variable {K : Type*} [Field K] [Algebra ℚ K] {V : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V]

/-- **The operator of a word of modes** `a₁₍ₙ₁₎ ⋯ a_k₍ₙ_k₎` on a module. -/
def wordOp {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K V M) (l : List (V × ℤ)) :
    Module.End K M :=
  (l.map fun c => S.act c.2 c.1).prod

section Words

variable {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K V M)

/-- The empty word acts as the identity. -/
@[simp] theorem wordOp_nil : wordOp S [] = 1 := rfl

/-- The operator of a word with a first letter. -/
theorem wordOp_cons (c : V × ℤ) (l : List (V × ℤ)) : wordOp S (c :: l) = S.act c.2 c.1 * wordOp S l := by
  simp [wordOp]

end Words

/-- The operators of the words lie in `adNil e` for the operator `e` of a twist datum. -/
theorem wordOp_mem_adNil (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (l : List (V × ℤ)) :
    wordOp X.mod l ∈ adNil (X.mod.act d.P d.u) := by
  induction l with
  | nil => exact one_mem _
  | cons c l ih => rw [wordOp_cons]; exact mul_mem (act_mem_adNil X.mod d.even d.P d.nil _ _) ih

/-- **The words on the first step of a tower are the extensions of the words on `X`.** -/
theorem wordOp_twistStep (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (l : List (V × ℤ)) :
    wordOp (twistStep d X).mod l = twistStepAct d X ⟨wordOp X.mod l, wordOp_mem_adNil d X l⟩ := by
  induction l with
  | nil => exact (map_one _).symm
  | cons c l ih =>
    rw [wordOp_cons, ih, twistStep_act, ← map_mul]
    congr 1

/-- The extension to the first step of a tower as a linear map. -/
def twistStepActLin (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) :
    adNil (X.mod.act d.P d.u) →ₗ[K] Module.End K (twistStep d X).carrier where
  toFun := twistStepAct d X
  map_add' := map_add _
  map_smul' c x := by
    have h := twAct_add_smul (e := X.mod.act d.P d.u) 0 x c
    rw [zero_add, twAct_zero, zero_add] at h
    exact h

/-- **Linear relations between words carry over to the first step of a tower.** -/
theorem wordOp_mem_span_twistStep (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) {l : List (V × ℤ)}
    {L : Set (List (V × ℤ))} (h : wordOp X.mod l ∈ Submodule.span K (wordOp X.mod '' L)) :
    wordOp (twistStep d X).mod l ∈ Submodule.span K (wordOp (twistStep d X).mod '' L) := by
  set A := adNil (X.mod.act d.P d.u)
  let ŵ : List (V × ℤ) → A := fun l => ⟨wordOp X.mod l, wordOp_mem_adNil d X l⟩
  have hX : wordOp X.mod '' L = A.val.toLinearMap '' (ŵ '' L) := by
    rw [Set.image_image]; rfl
  rw [hX, Submodule.span_image] at h
  obtain ⟨z, hz, hzl⟩ := Submodule.mem_map.mp h
  have hzl' : z = ŵ l := Subtype.ext hzl
  have hT : wordOp (twistStep d X).mod '' L = twistStepActLin d X '' (ŵ '' L) := by
    rw [Set.image_image]
    exact Set.image_congr fun l _ => wordOp_twistStep d X l
  rw [hT, Submodule.span_image, wordOp_twistStep]
  exact ⟨z, hz, by rw [hzl']; rfl⟩

/-- **Linear relations between words carry over to the tower.** -/
theorem wordOp_mem_span_twistTower (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {l : List (V × ℤ)} {L : Set (List (V × ℤ))} (h : wordOp X.mod l ∈ Submodule.span K (wordOp X.mod '' L)) :
    wordOp (twistTower Ds X).mod l ∈ Submodule.span K (wordOp (twistTower Ds X).mod '' L) := by
  induction Ds generalizing X with
  | nil => exact h
  | cons d Ds ih => exact ih (twistStep d X) (wordOp_mem_span_twistStep d X h)

/-! ### The filtration by the number of letters -/

/-- **The span of the images of the letters of `G`** in the tower: the space `𝔤̂T(X)`. -/
def towerCreationSpan (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (G : Set (V × ℤ)) :
    Submodule K (twistTower Ds X).carrier :=
  Submodule.span K {v | ∃ c ∈ G, ∃ u, v = (twistTower Ds X).mod.act c.2 c.1 u}

/-- The span `F s` of the vectors `u · v` with words `u` of at most `s` letters of `G` and `v ∈ Na`. -/
def wordFiltration {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K V M) {Uw : Type*}
    (uw : Uw → List (V × ℤ)) (Na : Submodule K M) (s : ℕ) : Submodule K M :=
  Submodule.span K {x | ∃ u, (uw u).length ≤ s ∧ ∃ v ∈ Na, x = wordOp S (uw u) v}

section Filtration

variable {M : Type*} [AddCommGroup M] [Module K M] (S : VertexSuperModule K V M) {Uw : Type*}
  (uw : Uw → List (V × ℤ)) (Na : Submodule K M)

/-- The filtration by the number of letters is increasing. -/
theorem wordFiltration_mono {s t : ℕ} (hst : s ≤ t) : wordFiltration S uw Na s ≤ wordFiltration S uw Na t :=
  Submodule.span_mono fun _ ⟨u, hu, v, hv, e⟩ => ⟨u, hu.trans hst, v, hv, e⟩

/-- A word with at most `s` letters applied to a vector of `Na` lies in the step `s` of the filtration. -/
theorem wordOp_mem_wordFiltration {s : ℕ} {u : Uw} (hu : (uw u).length ≤ s) {v : M} (hv : v ∈ Na) :
    wordOp S (uw u) v ∈ wordFiltration S uw Na s :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

end Filtration

/-! ### Monomials in the numerators -/

/-- The class `[x/e^0]` of the first step of a tower is zero. -/
theorem twistStepDiv_zero (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (x : X.carrier) :
    twistStepDiv d X 0 x = 0 :=
  twDiv_zero (e := X.mod.act d.P d.u) x

/-- Numerator and denominator of the classes of the first step can be multiplied by a power of `e`. -/
theorem twistStepDiv_pow_add (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (j k : ℕ) (x : X.carrier) :
    twistStepDiv d X (j + k) ((X.mod.act d.P d.u ^ j) x) = twistStepDiv d X k x :=
  congrArg Submodule.Quotient.mk (locDiv_pow (e := X.mod.act d.P d.u) x j k)

/-- **A vector `e^{-k} x` of the tower vanishes if one of the exponents is zero.** -/
theorem towerDiv_eq_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    {k : Fin Ds.length → ℕ} (hk : ∃ j, k j = 0) (x : X.carrier) : towerDiv Ds X k x = 0 := by
  induction Ds generalizing X with
  | nil => exact hk.choose.elim0
  | cons d Ds ih =>
    obtain ⟨j, hj⟩ := hk
    rw [towerDiv_cons]
    induction j using Fin.cases with
    | zero =>
      rw [show k ⟨0, Nat.succ_pos _⟩ = 0 from hj, twistStepDiv_zero]
      exact map_zero (towerDivLin Ds (twistStep d X) _)
    | succ j => exact ih (twistStep d X) ⟨j, hj⟩ _

/-- The monomial with all exponents zero is the identity. -/
theorem towerPow_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) : towerPow Ds X 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pow_zero _

/-- The iterated adjoint action with all exponents zero is the identity. -/
theorem towerAd_zero (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) : towerAd Ds X 0 = 1 :=
  List.prod_eq_one fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact pow_zero _

omit [Algebra ℚ K] in
/-- **A product of operators along a list with a nontrivial factor.** Let `f j n` be operators on the operators of
`M`, with `f j 0 = 1`, that preserve a set `P` and map `z` into `P` for `n ≠ 0`. Then the product of the `f j (I j)`
maps `z` into `P` if `I ≠ 0`. -/
theorem ofFn_prod_apply_mem {M : Type*} [AddCommGroup M] [Module K M] {r : ℕ}
    (f : Fin r → ℕ → Module.End K (Module.End K M)) {P : Set (Module.End K M)} {z : Module.End K M}
    (h0 : ∀ j, f j 0 = 1) (hP : ∀ j n, ∀ Z ∈ P, f j n Z ∈ P) (hz : ∀ j n, n ≠ 0 → f j n z ∈ P)
    {I : Fin r → ℕ} (hI : I ≠ 0) : (List.ofFn fun j => f j (I j)).prod z ∈ P := by
  induction r with
  | zero => exact absurd (funext fun j => j.elim0) hI
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, mul_apply_eq_comp]
    by_cases hI' : (fun j : Fin r => I j.succ) = 0
    · have h1 : (List.ofFn fun j : Fin r => f j.succ (I j.succ)).prod = 1 :=
        List.prod_eq_one fun x hx => by
          obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
          rw [show I j.succ = 0 from congrFun hI' j, h0]
      rw [h1, one_apply_eq_self]
      refine hz 0 (I 0) fun h00 => hI (funext fun j => ?_)
      induction j using Fin.cases with
      | zero => exact h00
      | succ j => exact congrFun hI' j
    · exact hP 0 _ _ (ih (fun j n => f j.succ n) (fun j => h0 _) (fun j n => hP _ n) (fun j n => hz _ n) hI')

/-- **Powers of the operator of the first step in the numerator**: `[e^m x/e^k] = [e^{m-k} x/e^{k-m}]`. -/
theorem twistStepDiv_pow (d : TwistDatum K V) (X : BundledSignedModule.{w} K V) (k m : ℕ) (x : X.carrier) :
    twistStepDiv d X k ((X.mod.act d.P d.u ^ m) x) =
      twistStepDiv d X (k - m) ((X.mod.act d.P d.u ^ (m - k)) x) := by
  rcases le_total m k with h | h
  · obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.sub_eq_zero_of_le (Nat.le_add_right m k'), pow_zero, one_apply_eq_self,
      twistStepDiv_pow_add]
  · obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.sub_eq_zero_of_le (Nat.le_add_right k m'), Nat.add_sub_cancel_left, twistStepDiv_zero, pow_add,
      mul_apply_eq_comp]
    exact (twistStepDiv_pow_add d X k 0 _).trans (twistStepDiv_zero d X _)

/-- The operator of a datum commutes with the monomials of the other data if it commutes with their operators. -/
theorem commute_pow_towerPow (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) {e : Module.End K X.carrier}
    (hc : ∀ j, Commute e (towerE Ds X j)) (a : ℕ) (m : Fin Ds.length → ℕ) : Commute (e ^ a) (towerPow Ds X m) :=
  (Commute.list_prod_right _ _ fun y hy => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    exact (hc j).pow_right _).pow_left a

/-- **Monomials in the numerator of the vectors of the tower**: `e^{-k}(e^m x) = e^{-(k-m)}(e^{m-k} x)`, with the
truncated differences of the exponents. -/
theorem towerDiv_towerPow (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V)
    (hcomm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)) (k m : Fin Ds.length → ℕ) (x : X.carrier) :
    towerDiv Ds X k (towerPow Ds X m x) = towerDiv Ds X (k - m) (towerPow Ds X (m - k) x) := by
  induction Ds generalizing X with
  | nil => rfl
  | cons d Ds ih =>
    have hc : ∀ j, Commute (X.mod.act d.P d.u) (towerE Ds X j) := fun j => hcomm 0 j.succ
    have hc' : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j) := fun i j => hcomm i.succ j.succ
    rw [towerDiv_cons, towerDiv_cons, towerPow_cons, towerPow_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      twistStepDiv_pow, ← mul_apply_eq_comp, (commute_pow_towerPow Ds X hc _ _).eq, mul_apply_eq_comp,
      ← towerPow_twistStepDiv d Ds X hc, ih (twistStep d X) (fun i j => commute_towerE_twistStep d Ds X (hc' i j)),
      towerPow_twistStepDiv d Ds X hc, ← mul_apply_eq_comp, ← (commute_pow_towerPow Ds X hc _ _).eq,
      mul_apply_eq_comp]
    rfl

/-! ### The hypotheses -/

/-- **The hypotheses for the coinvariants of the twist.** The words `uw u` consist of letters of `G`, and `u₀` is the
only empty word. The operators `e_j` of the twist data commute and preserve `Na`, and the vectors `e^k y_i` span `Na`.
`X` is free over the words in the letters of `G` on `Na`, in the order with the letters of `G` first: the vectors
`u · e^k y_i` form a basis of `X`. A letter `c` of `G` times a word `u` is, as an operator on `X`, a combination of
words `u' ≠ u₀` with at most one more letter (the straightening in the enveloping algebra of the letters of `G`). And
`e_j (u · v) - u · (e_j v)` has fewer letters of `G` than `u`, for `v ∈ Na` (the relations `[e_j, c] ∈ 𝔞`, `c ∈ G`). -/
structure IsCoinvFree (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (G : Set (V × ℤ))
    (Na : Submodule K X.carrier) {Uw ι : Type*} (uw : Uw → List (V × ℤ)) (u₀ : Uw) (y : ι → X.carrier) : Prop where
  /-- The words consist of letters of `G`. -/
  letters : ∀ u, ∀ c ∈ uw u, c ∈ G
  /-- `u₀` is the only empty word. -/
  empty : ∀ u, uw u = [] ↔ u = u₀
  /-- The operators of the twist data commute. -/
  comm : ∀ i j, Commute (towerE Ds X i) (towerE Ds X j)
  /-- The operators of the twist data preserve `Na`. -/
  stable : ∀ j, ∀ v ∈ Na, towerE Ds X j v ∈ Na
  /-- The vectors `y_i` belong to `Na`. -/
  mem : ∀ i, y i ∈ Na
  /-- The vectors `e^k y_i` span `Na`. -/
  span_na : Submodule.span K (Set.range fun x : (Fin Ds.length → ℕ) × ι => towerPow Ds X x.1 (y x.2)) = Na
  /-- The vectors `u · e^k y_i` are linearly independent. -/
  li : LinearIndependent K fun x : Uw × (Fin Ds.length → ℕ) × ι =>
    wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2))
  /-- The vectors `u · e^k y_i` span `X`. -/
  span : Submodule.span K (Set.range fun x : Uw × (Fin Ds.length → ℕ) × ι =>
    wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2))) = ⊤
  /-- A letter of `G` times a word `u` is, as an operator on `X`, a combination of words `u' ≠ u₀` with at most one
  more letter than `u`. -/
  creation : ∀ c ∈ G, ∀ u, wordOp X.mod (c :: uw u) ∈
    Submodule.span K (wordOp X.mod '' (uw '' {u' | u' ≠ u₀ ∧ (uw u').length ≤ (uw u).length + 1}))
  /-- The operators `e_j` act on the graded pieces of the filtration by the number of letters of `G` through `Na`. -/
  filt : ∀ j u, ∀ v ∈ Na, towerE Ds X j (wordOp X.mod (uw u) v) - wordOp X.mod (uw u) (towerE Ds X j v) ∈
    wordFiltration X.mod uw Na ((uw u).length - 1)

variable {Ds : List (TwistDatum K V)} {X : BundledSignedModule.{w} K V} {G : Set (V × ℤ)} {Na : Submodule K X.carrier}
  {Uw ι : Type*} {uw : Uw → List (V × ℤ)} {u₀ : Uw} {y : ι → X.carrier}

/-- **The filtration operators**: the operators that preserve `Na` and the filtration and that commute with the words
up to the next lower step of the filtration. -/
def IsFiltOp (S : VertexSuperModule K V X.carrier) (uw : Uw → List (V × ℤ)) (Na : Submodule K X.carrier)
    (E : Module.End K X.carrier) : Prop :=
  (∀ v ∈ Na, E v ∈ Na) ∧ (∀ s, ∀ x ∈ wordFiltration S uw Na s, E x ∈ wordFiltration S uw Na s) ∧
    ∀ u, ∀ v ∈ Na, E (wordOp S (uw u) v) - wordOp S (uw u) (E v) ∈ wordFiltration S uw Na ((uw u).length - 1)

namespace IsCoinvFree

/-- The word of `u₀` is empty. -/
theorem uw_u₀ (h : IsCoinvFree Ds X G Na uw u₀ y) : uw u₀ = [] := (h.empty u₀).mpr rfl

/-- The vectors of `Na` lie in the step `0` of the filtration. -/
theorem mem_wordFiltration_zero (h : IsCoinvFree Ds X G Na uw u₀ y) {v : X.carrier} (hv : v ∈ Na) :
    v ∈ wordFiltration X.mod uw Na 0 := by
  have := wordOp_mem_wordFiltration X.mod uw Na (u := u₀) (by rw [h.uw_u₀]) hv
  rwa [h.uw_u₀, wordOp_nil, one_apply_eq_self] at this

/-- **A letter of `G` raises the filtration by at most one.** -/
theorem act_mem_wordFiltration (h : IsCoinvFree Ds X G Na uw u₀ y) {c : V × ℤ} (hc : c ∈ G) {s : ℕ}
    {x : X.carrier} (hx : x ∈ wordFiltration X.mod uw Na s) :
    X.mod.act c.2 c.1 x ∈ wordFiltration X.mod uw Na (s + 1) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    -- `c · u` is a combination of words with at most one more letter
    have h1 := h.creation c hc u
    rw [← mul_apply_eq_comp, ← wordOp_cons]
    have h2 : Submodule.span K (wordOp X.mod '' (uw '' {u' | u' ≠ u₀ ∧ (uw u').length ≤ (uw u).length + 1})) ≤
        Submodule.comap (LinearMap.applyₗ v) (wordFiltration X.mod uw Na (s + 1)) := by
      rw [Submodule.span_le]
      rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
      exact wordOp_mem_wordFiltration X.mod uw Na (by have := hu'.2; omega) hv
    exact h2 h1
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- **A word in the letters of `G` raises the filtration by at most its length.** -/
theorem wordOp_mem_wordFiltration_add (h : IsCoinvFree Ds X G Na uw u₀ y) {l : List (V × ℤ)} (hl : ∀ c ∈ l, c ∈ G)
    {s : ℕ} {x : X.carrier} (hx : x ∈ wordFiltration X.mod uw Na s) :
    wordOp X.mod l x ∈ wordFiltration X.mod uw Na (s + l.length) := by
  induction l with
  | nil => simpa using hx
  | cons c l ih =>
    rw [wordOp_cons, mul_apply_eq_comp, List.length_cons, ← add_assoc]
    exact h.act_mem_wordFiltration (hl c (List.mem_cons_self ..))
      (ih fun c hc => hl c (List.mem_cons_of_mem _ hc))

/-- **The operators of the data preserve the filtration.** -/
theorem towerE_mem_wordFiltration (h : IsCoinvFree Ds X G Na uw u₀ y) (j : Fin Ds.length) {s : ℕ}
    {x : X.carrier} (hx : x ∈ wordFiltration X.mod uw Na s) : towerE Ds X j x ∈ wordFiltration X.mod uw Na s := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    rw [← sub_add_cancel (towerE Ds X j _) (wordOp X.mod (uw u) (towerE Ds X j v))]
    exact add_mem (wordFiltration_mono X.mod uw Na (by omega) (h.filt j u v hv))
      (wordOp_mem_wordFiltration X.mod uw Na hu (h.stable j v hv))
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

end IsCoinvFree

/-- The identity is a filtration operator. -/
theorem isFiltOp_one : IsFiltOp X.mod uw Na 1 := by
  refine ⟨fun v hv => hv, fun _ x hx => hx, fun u v _ => ?_⟩
  rw [one_apply_eq_self, one_apply_eq_self, sub_self]
  exact zero_mem _

/-- The product of two filtration operators is a filtration operator. -/
theorem IsFiltOp.mul {E₁ E₂ : Module.End K X.carrier} (h₁ : IsFiltOp X.mod uw Na E₁)
    (h₂ : IsFiltOp X.mod uw Na E₂) : IsFiltOp X.mod uw Na (E₁ * E₂) := by
  refine ⟨fun v hv => h₁.1 _ (h₂.1 v hv), fun s x hx => h₁.2.1 s _ (h₂.2.1 s x hx), fun u v hv => ?_⟩
  -- `E₁E₂ u - u E₁E₂ = E₁ (E₂ u - u E₂) + (E₁ u - u E₁) E₂`
  rw [mul_apply_eq_comp, mul_apply_eq_comp, show E₁ (E₂ (wordOp X.mod (uw u) v)) - wordOp X.mod (uw u) (E₁ (E₂ v)) =
    E₁ (E₂ (wordOp X.mod (uw u) v) - wordOp X.mod (uw u) (E₂ v)) +
      (E₁ (wordOp X.mod (uw u) (E₂ v)) - wordOp X.mod (uw u) (E₁ (E₂ v))) by rw [map_sub]; abel]
  exact add_mem (h₁.2.1 _ _ (h₂.2.2 u v hv)) (h₁.2.2 u _ (h₂.1 v hv))

/-- The products of lists of filtration operators are filtration operators. -/
theorem isFiltOp_prod {L : List (Module.End K X.carrier)} (hL : ∀ E ∈ L, IsFiltOp X.mod uw Na E) :
    IsFiltOp X.mod uw Na L.prod := by
  induction L with
  | nil => exact isFiltOp_one
  | cons E L ih =>
    rw [List.prod_cons]
    exact (hL E (List.mem_cons_self ..)).mul (ih fun E' hE' => hL E' (List.mem_cons_of_mem _ hE'))

/-- The powers of a filtration operator are filtration operators. -/
theorem IsFiltOp.pow {E : Module.End K X.carrier} (hE : IsFiltOp X.mod uw Na E) (n : ℕ) :
    IsFiltOp X.mod uw Na (E ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isFiltOp_one
  | succ n ih => rw [pow_succ]; exact ih.mul hE

namespace IsCoinvFree

/-- The operators of the data are filtration operators. -/
theorem isFiltOp_towerE (h : IsCoinvFree Ds X G Na uw u₀ y) (j : Fin Ds.length) :
    IsFiltOp X.mod uw Na (towerE Ds X j) :=
  ⟨h.stable j, fun _ _ hx => h.towerE_mem_wordFiltration j hx, fun u v hv => h.filt j u v hv⟩

/-- **The monomials in the operators of the data are filtration operators.** -/
theorem isFiltOp_towerPow (h : IsCoinvFree Ds X G Na uw u₀ y) (k : Fin Ds.length → ℕ) :
    IsFiltOp X.mod uw Na (towerPow Ds X k) :=
  isFiltOp_prod fun E hE => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hE
    exact (h.isFiltOp_towerE j).pow _

/-- **The filtration in the basis `u · e^k y_i`**: the step `s` lies in the span of the basis vectors with at most `s`
letters of `G`. -/
theorem wordFiltration_le_span (h : IsCoinvFree Ds X G Na uw u₀ y) (s : ℕ) :
    wordFiltration X.mod uw Na s ≤ Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2))) '' {x | (uw x.1).length ≤ s}) := by
  rw [wordFiltration, Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  -- `v` is a combination of the vectors `e^k y_i`
  rw [← h.span_na] at hv
  have h1 : Submodule.span K (Set.range fun x : (Fin Ds.length → ℕ) × ι => towerPow Ds X x.1 (y x.2)) ≤
      Submodule.comap (wordOp X.mod (uw u)) (Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
        wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2))) '' {x | (uw x.1).length ≤ s})) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    exact Submodule.subset_span ⟨(u, x), hu, rfl⟩
  exact h1 hv

/-- **The vectors `e^k (u · y_i)` are unitriangular against the basis `u · e^k y_i`**: the difference has fewer
letters of `G`. -/
theorem powFirst_sub_mem (h : IsCoinvFree Ds X G Na uw u₀ y) (x : Uw × (Fin Ds.length → ℕ) × ι) :
    towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2)) - wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2)) ∈
      Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
        wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2))) '' {x' | (uw x'.1).length < (uw x.1).length}) := by
  by_cases hx : x.1 = u₀
  · rw [hx, h.uw_u₀, wordOp_nil, one_apply_eq_self, one_apply_eq_self, sub_self]
    exact zero_mem _
  · have hl : 1 ≤ (uw x.1).length := List.length_pos_iff.mpr fun he => hx ((h.empty _).mp he)
    refine Submodule.span_mono (Set.image_mono fun x' hx' => ?_)
      (h.wordFiltration_le_span ((uw x.1).length - 1) ?_)
    · have := show (uw x'.1).length ≤ (uw x.1).length - 1 from hx'
      exact (show (uw x'.1).length < (uw x.1).length by omega)
    · exact (h.isFiltOp_towerPow x.2.1).2.2 x.1 (y x.2.2) (h.mem _)

/-- **The vectors `e^k (u · y_i)` are linearly independent.** -/
theorem linearIndependent_powFirst (h : IsCoinvFree Ds X G Na uw u₀ y) :
    LinearIndependent K fun x : Uw × (Fin Ds.length → ℕ) × ι => towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2)) :=
  linearIndependent_of_unitriangular (fun x => (uw x.1).length) h.li h.powFirst_sub_mem

/-- **The vectors `e^k (u · y_i)` span `X`.** -/
theorem span_powFirst (h : IsCoinvFree Ds X G Na uw u₀ y) :
    Submodule.span K (Set.range fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2))) = ⊤ :=
  span_of_unitriangular (fun x => (uw x.1).length) h.span h.powFirst_sub_mem

/-- **The filtration in the basis `e^k (u · y_i)`**: the step `s` lies in the span of the basis vectors with at most
`s` letters of `G`. -/
theorem wordFiltration_le_span_powFirst (h : IsCoinvFree Ds X G Na uw u₀ y) (s : ℕ) :
    wordFiltration X.mod uw Na s ≤ Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2))) '' {x | (uw x.1).length ≤ s}) := by
  refine (h.wordFiltration_le_span s).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hm := mem_span_of_unitriangular (R := K)
    (b := fun x : Uw × (Fin Ds.length → ℕ) × ι => wordOp X.mod (uw x.1) (towerPow Ds X x.2.1 (y x.2.2)))
    (w := fun x : Uw × (Fin Ds.length → ℕ) × ι => towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2)))
    (fun x => (uw x.1).length) h.powFirst_sub_mem x
  refine Submodule.span_mono (Set.image_mono fun x' hx' => ?_) hm
  exact (show (uw x'.1).length ≤ s from (show (uw x'.1).length ≤ (uw x.1).length from hx').trans hx)

end IsCoinvFree

/-- **The vectors `e^{-(k+1)}(u · y_i)` of the tower**, the twist of the basis `e^k (u · y_i)` of `X`. -/
def towerWordBasis (Ds : List (TwistDatum K V)) (X : BundledSignedModule.{w} K V) (uw : Uw → List (V × ℤ))
    (y : ι → X.carrier) (x : Uw × (Fin Ds.length → ℕ) × ι) : (twistTower Ds X).carrier :=
  towerDiv Ds X (x.2.1 + 1) (wordOp X.mod (uw x.1) (y x.2.2))

/-- The reindexing `(u, k, i) ↦ (k, (u, i))`. -/
def wordIdx (r : ℕ) (Uw ι : Type*) : Uw × (Fin r → ℕ) × ι ≃ (Fin r → ℕ) × (Uw × ι) where
  toFun x := (x.2.1, x.1, x.2.2)
  invFun x := (x.2.1, x.1, x.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The span of the vectors `e^{-(k+1)}(u · y_i)` with at most `s` letters increases with `s`. -/
theorem span_towerWordBasis_mono {s t : ℕ} (hst : s ≤ t) :
    Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s}) ≤
      Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ t}) :=
  Submodule.span_mono (Set.image_mono fun _ hx => (show _ ≤ s from hx).trans hst)

namespace IsCoinvFree

/-- The vectors `e^k (u · y_i)` indexed by `(k, (u, i))` span `X`. -/
theorem span_powFirst' (h : IsCoinvFree Ds X G Na uw u₀ y) :
    Submodule.span K (Set.range fun kb : (Fin Ds.length → ℕ) × (Uw × ι) =>
      towerPow Ds X kb.1 (wordOp X.mod (uw kb.2.1) (y kb.2.2))) = ⊤ := by
  rw [← h.span_powFirst]
  congr 1
  ext z
  exact ⟨fun ⟨kb, e⟩ => ⟨(wordIdx _ _ _).symm kb, e⟩, fun ⟨x, e⟩ => ⟨wordIdx _ _ _ x, e⟩⟩

/-- **The vectors `e^{-(k+1)}(u · y_i)` are linearly independent.** -/
theorem linearIndependent_towerWordBasis (h : IsCoinvFree Ds X G Na uw u₀ y) :
    LinearIndependent K (towerWordBasis Ds X uw y) := by
  have hb := h.linearIndependent_powFirst.comp (wordIdx _ _ _).symm (wordIdx _ _ _).symm.injective
  have h1 := (twistTower_linearIndependent (b := fun ui : Uw × ι => wordOp X.mod (uw ui.1) (y ui.2)) h.comm hb
    h.span_powFirst').comp (wordIdx _ _ _) (wordIdx _ _ _).injective
  exact h1

/-- **The vectors `e^{-(k+1)}(u · y_i)` span the tower.** -/
theorem span_towerWordBasis (h : IsCoinvFree Ds X G Na uw u₀ y) :
    Submodule.span K (Set.range (towerWordBasis Ds X uw y)) = ⊤ := by
  rw [← twistTower_span (b := fun ui : Uw × ι => wordOp X.mod (uw ui.1) (y ui.2)) h.comm h.span_powFirst']
  congr 1
  ext z
  exact ⟨fun ⟨x, e⟩ => ⟨wordIdx _ _ _ x, e⟩, fun ⟨kb, e⟩ => ⟨(wordIdx _ _ _).symm kb, e⟩⟩

/-- **The fractions with numerators in the step `s` of the filtration** lie in the span of the vectors
`e^{-(k+1)}(u · y_i)` with at most `s` letters of `G`. -/
theorem towerDiv_mem_span (h : IsCoinvFree Ds X G Na uw u₀ y) {s : ℕ} {x : X.carrier}
    (hx : x ∈ wordFiltration X.mod uw Na s) (k : Fin Ds.length → ℕ) :
    towerDiv Ds X k x ∈ Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s}) := by
  have h2 : Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2))) '' {x | (uw x.1).length ≤ s}) ≤
      Submodule.comap (towerDivLin Ds X k)
        (Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s})) := by
    rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    show towerDivLin Ds X k (towerPow Ds X x.2.1 (wordOp X.mod (uw x.1) (y x.2.2))) ∈
      Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s})
    rw [towerDivLin_apply, towerDiv_towerPow Ds X h.comm]
    by_cases hk : ∃ j, k j ≤ x.2.1 j
    · obtain ⟨j, hj⟩ := hk
      rw [towerDiv_eq_zero Ds X ⟨j, by rw [Pi.sub_apply]; omega⟩]
      exact zero_mem _
    · push Not at hk
      have e1 : x.2.1 - k = 0 := funext fun j => Nat.sub_eq_zero_of_le (hk j).le
      have e2 : k - x.2.1 = (k - x.2.1 - 1) + 1 := funext fun j => by
        rw [Pi.add_apply, Pi.sub_apply, Pi.sub_apply, Pi.one_apply, Pi.sub_apply]
        have := hk j
        omega
      rw [e1, towerPow_zero, one_apply_eq_self, e2]
      exact Submodule.subset_span ⟨(x.1, k - x.2.1 - 1, x.2.2), hx, rfl⟩
  exact h2 (h.wordFiltration_le_span_powFirst s hx)

/-- **The commutator of an operator of the data with a letter of `G` preserves the filtration.** -/
theorem adOp_act_mem (h : IsCoinvFree Ds X G Na uw u₀ y) (j : Fin Ds.length) {c : V × ℤ} (hc : c ∈ G) {s : ℕ}
    {x : X.carrier} (hx : x ∈ wordFiltration X.mod uw Na s) :
    adOp (towerE Ds X j) (X.mod.act c.2 c.1) x ∈ wordFiltration X.mod uw Na s := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, v, hv, rfl⟩ := hx
    set e := towerE Ds X j
    set a := X.mod.act c.2 c.1
    rw [adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    -- `e (c u v) - c u (e v)`: the word `c u` is a combination of words with at most one more letter
    have hA : e (a (wordOp X.mod (uw u) v)) - a (wordOp X.mod (uw u) (e v)) ∈
        wordFiltration X.mod uw Na (uw u).length := by
      let Φ : Module.End K X.carrier →ₗ[K] X.carrier := e ∘ₗ LinearMap.applyₗ v - LinearMap.applyₗ (e v)
      have hΦ : Submodule.span K (wordOp X.mod '' (uw '' {u' | u' ≠ u₀ ∧ (uw u').length ≤ (uw u).length + 1})) ≤
          Submodule.comap Φ (wordFiltration X.mod uw Na (uw u).length) := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        exact wordFiltration_mono X.mod uw Na (by have := hu'.2; omega) (h.filt j u' v hv)
      have h1 := hΦ (h.creation c hc u)
      rwa [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply,
        LinearMap.applyₗ_apply_apply, wordOp_cons, mul_apply_eq_comp, mul_apply_eq_comp] at h1
    -- `c (e u v - u e v)` has at most as many letters as `u`
    have hB : a (e (wordOp X.mod (uw u) v) - wordOp X.mod (uw u) (e v)) ∈
        wordFiltration X.mod uw Na (uw u).length := by
      by_cases hu₀ : u = u₀
      · rw [hu₀, h.uw_u₀, wordOp_nil, one_apply_eq_self, one_apply_eq_self, sub_self, map_zero]
        exact zero_mem _
      · have hl : 1 ≤ (uw u).length := List.length_pos_iff.mpr fun he => hu₀ ((h.empty _).mp he)
        have := h.act_mem_wordFiltration hc (h.filt j u v hv)
        rwa [Nat.sub_add_cancel hl] at this
    rw [show e (a (wordOp X.mod (uw u) v)) - a (e (wordOp X.mod (uw u) v)) =
      (e (a (wordOp X.mod (uw u) v)) - a (wordOp X.mod (uw u) (e v))) -
        a (e (wordOp X.mod (uw u) v) - wordOp X.mod (uw u) (e v)) by rw [map_sub]; abel]
    exact wordFiltration_mono X.mod uw Na hu (sub_mem hA hB)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **The iterated commutators of a letter of `G` with the operators of the data preserve the filtration**, if at
least one commutator is taken. -/
theorem towerAd_act_mem (h : IsCoinvFree Ds X G Na uw u₀ y) {c : V × ℤ} (hc : c ∈ G) {I : Fin Ds.length → ℕ}
    (hI : I ≠ 0) {s : ℕ} {x : X.carrier} (hx : x ∈ wordFiltration X.mod uw Na s) :
    towerAd Ds X I (X.mod.act c.2 c.1) x ∈ wordFiltration X.mod uw Na s := by
  let P : Set (Module.End K X.carrier) :=
    {Z | ∀ s, ∀ x ∈ wordFiltration X.mod uw Na s, Z x ∈ wordFiltration X.mod uw Na s}
  -- the commutator with an operator of the data preserves `P`
  have hP1 : ∀ j, ∀ Z ∈ P, adOp (towerE Ds X j) Z ∈ P := fun j Z hZ s x hx => by
    rw [adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp]
    exact sub_mem (h.towerE_mem_wordFiltration j (hZ s x hx)) (hZ s _ (h.towerE_mem_wordFiltration j hx))
  have hP : ∀ j n, ∀ Z ∈ P, (adOp (towerE Ds X j) ^ n) Z ∈ P := fun j n => by
    induction n with
    | zero => exact fun Z hZ => hZ
    | succ n ih => exact fun Z hZ => by rw [pow_succ', mul_apply_eq_comp]; exact hP1 j _ (ih Z hZ)
  have hz : ∀ j n, n ≠ 0 → (adOp (towerE Ds X j) ^ n) (X.mod.act c.2 c.1) ∈ P := fun j n hn => by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, mul_apply_eq_comp]
    exact hP j m _ fun s x hx => h.adOp_act_mem j hc hx
  exact ofFn_prod_apply_mem (fun j n => adOp (towerE Ds X j) ^ n) (fun j => pow_zero _) hP hz hI s x hx

/-- **A letter of `G` on a fraction of the tower**: `c (e^{-k} x) - e^{-k} (c x)` is a combination of the vectors
`e^{-(k'+1)}(u · y_i)` with at most `s` letters of `G`, if `x` has at most `s` letters. -/
theorem act_towerDiv_sub_mem (h : IsCoinvFree Ds X G Na uw u₀ y) {c : V × ℤ} (hc : c ∈ G) {s : ℕ} {x : X.carrier}
    (hx : x ∈ wordFiltration X.mod uw Na s) (k : Fin Ds.length → ℕ) :
    (twistTower Ds X).mod.act c.2 c.1 (towerDiv Ds X k x) - towerDiv Ds X k (X.mod.act c.2 c.1 x) ∈
      Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s}) := by
  classical
  -- the Ore formula, summed over a box that contains `0`
  obtain ⟨N, hN⟩ := exists_towerAd_eq_zero Ds X (X.mod.act c.2 c.1)
    (fun j => act_mem_adNil X.mod (Ds.get j).even (Ds.get j).P (Ds.get j).nil c.2 c.1)
    (fun i j => mem_adNil_of_commute (h.comm j i))
  rw [twistTower_act_towerDiv_of_box Ds X c.2 c.1 (N + 1) (fun I ⟨j, hj⟩ => hN I ⟨j, by omega⟩) k x,
    ← Finset.add_sum_erase _ _ (a := 0) (Fintype.mem_piFinset.mpr fun _ => Finset.mem_range.mpr (Nat.succ_pos N))]
  simp only [Pi.zero_apply, add_zero, Nat.choose_zero_right, Finset.prod_const_one, Nat.cast_one, one_smul,
    towerAd_zero, one_apply_eq_self, add_sub_cancel_left]
  -- the terms with a nonzero multi-index have the numerators in the step `s`
  exact Submodule.sum_mem _ fun I hI => Submodule.smul_mem _ _
    (h.towerDiv_mem_span (h.towerAd_act_mem hc (Finset.ne_of_mem_erase hI) hx) _)

/-- **A letter of `G` on the tower raises the number of letters by at most one.** -/
theorem act_mem_span (h : IsCoinvFree Ds X G Na uw u₀ y) {c : V × ℤ} (hc : c ∈ G) {s : ℕ}
    {z : (twistTower Ds X).carrier}
    (hz : z ∈ Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s})) :
    (twistTower Ds X).mod.act c.2 c.1 z ∈
      Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ s + 1}) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, rfl⟩ := hz
    have hx' : wordOp X.mod (uw x.1) (y x.2.2) ∈ wordFiltration X.mod uw Na s :=
      wordOp_mem_wordFiltration X.mod uw Na hx (h.mem _)
    rw [towerWordBasis, ← sub_add_cancel ((twistTower Ds X).mod.act c.2 c.1 _)
      (towerDiv Ds X (x.2.1 + 1) (X.mod.act c.2 c.1 (wordOp X.mod (uw x.1) (y x.2.2))))]
    exact add_mem (span_towerWordBasis_mono (Nat.le_succ s) (h.act_towerDiv_sub_mem hc hx' _))
      (h.towerDiv_mem_span (h.act_mem_wordFiltration hc hx') _)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- **A word in the letters of `G` on a fraction of the tower**: `u (e^{-k} v) - e^{-k} (u v)` has fewer letters of
`G` than `u`, for `v ∈ Na`. -/
theorem wordOp_towerDiv_sub_mem (h : IsCoinvFree Ds X G Na uw u₀ y) {l : List (V × ℤ)} (hl : ∀ c ∈ l, c ∈ G)
    {v : X.carrier} (hv : v ∈ Na) (k : Fin Ds.length → ℕ) :
    wordOp (twistTower Ds X).mod l (towerDiv Ds X k v) - towerDiv Ds X k (wordOp X.mod l v) ∈
      Submodule.span K (towerWordBasis Ds X uw y '' {x | (uw x.1).length ≤ l.length - 1}) := by
  induction l with
  | nil =>
    rw [wordOp_nil, wordOp_nil, one_apply_eq_self, one_apply_eq_self, sub_self]
    exact zero_mem _
  | cons c l ih =>
    have hc := hl c (List.mem_cons_self ..)
    have hl' : ∀ c ∈ l, c ∈ G := fun c' hc' => hl c' (List.mem_cons_of_mem _ hc')
    rw [wordOp_cons, wordOp_cons, mul_apply_eq_comp, mul_apply_eq_comp, List.length_cons, Nat.add_sub_cancel]
    by_cases hne : l = []
    · subst hne
      rw [wordOp_nil, wordOp_nil, one_apply_eq_self, one_apply_eq_self]
      exact h.act_towerDiv_sub_mem hc (h.mem_wordFiltration_zero hv) k
    · have hlen : 1 ≤ l.length := List.length_pos_iff.mpr hne
      have hlv : wordOp X.mod l v ∈ wordFiltration X.mod uw Na l.length := by
        simpa using h.wordOp_mem_wordFiltration_add hl' (h.mem_wordFiltration_zero hv)
      rw [show (twistTower Ds X).mod.act c.2 c.1 (wordOp (twistTower Ds X).mod l (towerDiv Ds X k v)) -
          towerDiv Ds X k (X.mod.act c.2 c.1 (wordOp X.mod l v)) =
        (twistTower Ds X).mod.act c.2 c.1 (wordOp (twistTower Ds X).mod l (towerDiv Ds X k v) -
          towerDiv Ds X k (wordOp X.mod l v)) +
            ((twistTower Ds X).mod.act c.2 c.1 (towerDiv Ds X k (wordOp X.mod l v)) -
              towerDiv Ds X k (X.mod.act c.2 c.1 (wordOp X.mod l v))) by rw [map_sub]; abel]
      refine add_mem ?_ (h.act_towerDiv_sub_mem hc hlv k)
      have := h.act_mem_span hc (ih hl')
      rwa [Nat.sub_add_cancel hlen] at this

/-- **The vectors `u · e^{-(k+1)} y_i` are unitriangular against the basis `e^{-(k+1)}(u · y_i)`.** -/
theorem ufirst_sub_mem (h : IsCoinvFree Ds X G Na uw u₀ y) (x : Uw × (Fin Ds.length → ℕ) × ι) :
    wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2)) - towerWordBasis Ds X uw y x ∈
      Submodule.span K (towerWordBasis Ds X uw y '' {x' | (uw x'.1).length < (uw x.1).length}) := by
  rw [towerWordBasis]
  by_cases hx : x.1 = u₀
  · rw [hx, h.uw_u₀, wordOp_nil, wordOp_nil, one_apply_eq_self, one_apply_eq_self, sub_self]
    exact zero_mem _
  · have hl : 1 ≤ (uw x.1).length := List.length_pos_iff.mpr fun he => hx ((h.empty _).mp he)
    refine Submodule.span_mono (Set.image_mono fun x' hx' => ?_)
      (h.wordOp_towerDiv_sub_mem (h.letters x.1) (h.mem x.2.2) (x.2.1 + 1))
    exact (show (uw x'.1).length < (uw x.1).length by
      have := show (uw x'.1).length ≤ (uw x.1).length - 1 from hx'; omega)

end IsCoinvFree

/-- **The basis of the vectors `u · (e^{-(k+1)} y_i)` of `T(X)`**, the words of `G` acting on the tower. -/
theorem IsCoinvFree.linearIndependent_ufirst (h : IsCoinvFree Ds X G Na uw u₀ y) :
    LinearIndependent K fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2)) :=
  linearIndependent_of_unitriangular (fun x => (uw x.1).length) h.linearIndependent_towerWordBasis h.ufirst_sub_mem

/-- **The vectors `u · (e^{-(k+1)} y_i)` span `T(X)`.** -/
theorem IsCoinvFree.span_ufirst (h : IsCoinvFree Ds X G Na uw u₀ y) :
    Submodule.span K (Set.range fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) = ⊤ :=
  span_of_unitriangular (fun x => (uw x.1).length) h.span_towerWordBasis h.ufirst_sub_mem

/-- **The span of the images of the letters of `G` in the tower** is the span of the basis vectors
`u · (e^{-(k+1)} y_i)` with `u ≠ u₀`. -/
theorem IsCoinvFree.towerCreationSpan_eq (h : IsCoinvFree Ds X G Na uw u₀ y) :
    towerCreationSpan Ds X G = Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
      wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) '' {x | x.1 ≠ u₀}) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rintro _ ⟨c, hc, z, rfl⟩
    -- `c · z` for `z` in the span of the basis: the operator identity `c · u = ∑ u'` carries over to the tower
    have hz : z ∈ Submodule.span K (Set.range fun x : Uw × (Fin Ds.length → ℕ) × ι =>
        wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) := h.span_ufirst ▸ trivial
    have h1 : Submodule.span K (Set.range fun x : Uw × (Fin Ds.length → ℕ) × ι =>
        wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) ≤
        Submodule.comap ((twistTower Ds X).mod.act c.2 c.1) (Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
          wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) '' {x | x.1 ≠ u₀})) := by
      rw [Submodule.span_le]
      rintro _ ⟨x, rfl⟩
      have h2 := wordOp_mem_span_twistTower Ds X (h.creation c hc x.1)
      let ev : Module.End K (twistTower Ds X).carrier →ₗ[K] (twistTower Ds X).carrier :=
        LinearMap.applyₗ (towerDiv Ds X (x.2.1 + 1) (y x.2.2))
      have h3 : Submodule.span K (wordOp (twistTower Ds X).mod ''
          (uw '' {u' | u' ≠ u₀ ∧ (uw u').length ≤ (uw x.1).length + 1})) ≤
          Submodule.comap ev (Submodule.span K ((fun x : Uw × (Fin Ds.length → ℕ) × ι =>
            wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2))) '' {x | x.1 ≠ u₀})) := by
        rw [Submodule.span_le]
        rintro _ ⟨_, ⟨u', hu', rfl⟩, rfl⟩
        exact Submodule.subset_span ⟨(u', x.2), hu'.1, rfl⟩
      have h4 := h3 h2
      rwa [Submodule.mem_comap, LinearMap.applyₗ_apply_apply, wordOp_cons, mul_apply_eq_comp] at h4
    exact h1 hz
  · rintro _ ⟨x, hx, rfl⟩
    -- a nonempty word starts with a letter of `G`
    obtain ⟨c, l, hcl⟩ := List.exists_cons_of_ne_nil fun he => hx ((h.empty _).mp he)
    refine Submodule.subset_span ⟨c, h.letters x.1 c (hcl ▸ List.mem_cons_self ..),
      wordOp (twistTower Ds X).mod l (towerDiv Ds X (x.2.1 + 1) (y x.2.2)), ?_⟩
    change wordOp (twistTower Ds X).mod (uw x.1) (towerDiv Ds X (x.2.1 + 1) (y x.2.2)) = _
    rw [hcl, wordOp_cons, mul_apply_eq_comp]

/-- **The coinvariants of the twist: linear independence.** -/
theorem IsCoinvFree.linearIndependent_coinv (h : IsCoinvFree Ds X G Na uw u₀ y) :
    LinearIndependent K fun x : (Fin Ds.length → ℕ) × ι =>
      Submodule.Quotient.mk (p := towerCreationSpan Ds X G) (towerDiv Ds X (x.1 + 1) (y x.2)) := by
  have h1 := coinv_linearIndependent u₀ h.linearIndependent_ufirst h.towerCreationSpan_eq
  simp only [h.uw_u₀, wordOp_nil, one_apply_eq_self] at h1
  exact h1

/-- **The coinvariants of the twist: the classes span.** -/
theorem IsCoinvFree.span_coinv (h : IsCoinvFree Ds X G Na uw u₀ y) :
    Submodule.span K (Set.range fun x : (Fin Ds.length → ℕ) × ι =>
      Submodule.Quotient.mk (p := towerCreationSpan Ds X G) (towerDiv Ds X (x.1 + 1) (y x.2))) = ⊤ := by
  have h1 := coinv_span u₀ h.span_ufirst h.towerCreationSpan_eq
  simp only [h.uw_u₀, wordOp_nil, one_apply_eq_self] at h1
  exact h1

end Twist

end W1Infinity.BRST.Twisting

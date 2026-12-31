module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import VertexAlgebraTools.OperatorProducts.Basis
public import VertexAlgebraTools.Basic.EvenAlgebras

import VertexAlgebraTools.Algebra.Determinants

/-!
# Change of the base ring, and semicontinuity of the rank

Let `f : R → S` be a homomorphism of commutative `ℚ`-algebras, and let `D` be a list of linear operator products over
`R`. Let `D'` be the list over `S` with the images of the coefficients (`IsBaseChangeOf f D D'`). Then there is a map
`Voa.baseChange : D.Voa → D'.Voa` that is semilinear over `f`. It maps words in the generators to the same words
(`Voa.baseChange_word`), so it preserves the parity (`Voa.baseChange_proj`), and it preserves the vacuum and all
products (`Voa.baseChange_isSemilinearHom`). For the proof of the last statement one writes the first factor of a
product as a word and applies the iterate formula, which reduces the length of the word.

**Semicontinuity of the rank** (`linearIndependent_baseChange`). Let `f : R → K` and `g : R → F` be homomorphisms to
fields, and let `g` be injective. Let `D` and its base change to `F` satisfy skew-symmetry and the Jacobi identity
(`IsLie`). If the images of `u₁, …, u_k ∈ D.Voa` in an algebra over `K` are linearly independent, then so are the images
over `F`. For example, let `R` be the ring of power series in a parameter `t`, `F` its field of fractions, and `f` the
evaluation at `t = 0`. Then the rank of a family of vectors that depends on `t` cannot be larger at `t = 0` than for
generic `t`.

For the proof one writes the vectors in the basis of ordered words. The coordinates are a matrix with `k` rows and
entries in `R`. It has a minor of size `k` whose image in `K` is not zero (`exists_minor_ne_zero`). So the minor is not
zero in `R`, and its image in `F` is not zero. The images of the ordered words over `F` are linearly independent,
because they are ordered words, too.

*Source.* The argument with a determinant that does not vanish in the limit is that of Lemma 3.2 of Creutzig and
Linshaw, arXiv:1407.8512, where it is applied to strong generators.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

/-! ### Semilinear homomorphisms -/

section Semilinear

variable {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S] {σ : R →+* S} {V W : Type*}
  [AddCommGroup V] [Module R V] [VertexSuperAlgebra R V] [AddCommGroup W] [Module S W] [VertexSuperAlgebra S W]

/-- A map of vertex superalgebras that is semilinear over a homomorphism `σ` of the base rings and preserves the vacuum
and all products. This is another name for `VertexAlgebraTools.IsVertexHom`. -/
abbrev IsSemilinearHom (φ : V →ₛₗ[σ] W) : Prop := IsVertexHom φ

namespace IsSemilinearHom

variable {φ : V →ₛₗ[σ] W}

/-- The two conditions for a semilinear homomorphism. -/
theorem mk (map_vac : φ (vac (𝕜 := R)) = vac (𝕜 := S))
    (map_prod : ∀ (n : ℤ) (a b : V), φ (prod (𝕜 := R) n a b) = prod (𝕜 := S) n (φ a) (φ b)) : IsSemilinearHom φ :=
  ⟨map_vac, map_prod⟩

variable (h : IsSemilinearHom φ)

include h

/-- The vacuum is preserved. -/
theorem map_vac : φ (vac (𝕜 := R)) = vac (𝕜 := S) := IsVertexHom.map_vac h

/-- The products are preserved. -/
theorem map_prod (n : ℤ) (a b : V) : φ (prod (𝕜 := R) n a b) = prod (𝕜 := S) n (φ a) (φ b) :=
  IsVertexHom.map_prod h n a b

/-- A semilinear homomorphism commutes with the translation operators. -/
theorem map_T (a : V) : φ (T (𝕜 := R) a) = T (𝕜 := S) (φ a) := IsVertexHom.map_T h a

/-- The composition of a semilinear homomorphism with a homomorphism over the second ring. -/
theorem hom_comp {U : Type*} [AddCommGroup U] [Module S U] [VertexSuperAlgebra S U] (f : VertexAlgHom S W U) :
    IsSemilinearHom (f.toLinearMap ∘ₛₗ φ) where
  map_vac := (congrArg f h.map_vac).trans f.map_vac
  map_prod n a b := (congrArg f (h.map_prod n a b)).trans (f.map_prod n _ _)

end IsSemilinearHom

/-- A homomorphism of vertex superalgebras is a semilinear homomorphism over the identity. -/
theorem isSemilinearHom_of_hom {U : Type*} [AddCommGroup U] [Module R U] [VertexSuperAlgebra R U]
    (f : VertexAlgHom R V U) : IsSemilinearHom f.toLinearMap := ⟨f.map_vac, f.map_prod⟩

end Semilinear

namespace LinearOPE

/-! ### The base change of a list of operator products -/

section Data

variable {R S G : Type*} [CommRing R] [CommRing S]

/-- `D'` is the base change of `D` along the ring homomorphism `f`: the coefficients of the operator products `D'` are
the images of the coefficients of `D`. -/
structure IsBaseChangeOf (f : R →+* S) (D : LinearOPE R G) (D' : LinearOPE S G) : Prop where
  /-- The parities are the same. -/
  par : D'.par = D.par
  /-- The coefficients of the generators in `a₍₀₎b`. -/
  lin : ∀ a b, D'.lin a b = (D.lin a b).mapRange f (map_zero f)
  /-- The coefficient of the vacuum in `a₍₀₎b`. -/
  simple : ∀ a b, D'.simple a b = f (D.simple a b)
  /-- The coefficient of the vacuum in `a₍₁₎b`. -/
  double : ∀ a b, D'.double a b = f (D.double a b)

/-- Ring homomorphisms preserve the signs `(-1)^p`. -/
theorem map_sgn (f : R →+* S) (p : Parity) : f (sgn R p) = sgn S p := map_koszulSign f _ _

/-- The image of a linear combination under a semilinear map. -/
private theorem map_linComb_semilinear {ι M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]
    {f : R →+* S} (φ : M →ₛₗ[f] N) (v : ι → M) (l : ι →₀ R) : φ (Finsupp.linearCombination R v l) =
      Finsupp.linearCombination S (fun c => φ (v c)) (l.mapRange f (map_zero f)) := by
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
    Finsupp.sum_mapRange_index (h := fun i a => a • φ (v i)) fun c => zero_smul S _, map_finsuppSum]
  simp only [map_smulₛₗ]

variable {f : R →+* S} {D : LinearOPE R G} {D' : LinearOPE S G} (h : IsBaseChangeOf f D D')

include h

/-- The base change of the scalars in the commutators of the modes. -/
theorem IsBaseChangeOf.const (a b : G) (m n : ℤ) : D'.const a b m n = f (D.const a b m n) := by
  simp only [LinearOPE.const, h.simple, h.double, map_add, apply_ite f, map_mul, map_intCast, map_zero]

/-- The homomorphism of rings between the mode algebras that maps `a₍ₘ₎` to `a₍ₘ₎` and is `f` on the scalars. -/
def modeMap : D.ModeAlg →+* D'.ModeAlg :=
  -- the mode algebra over `S` as an algebra over `R`
  letI := Algebra.compHom D'.ModeAlg f
  (ModeAlg.lift (D := D) (f := fun a m => ModeAlg.mode D' a m) fun a b m n => by
    have e1 : ∀ (r : R) (x : D'.ModeAlg), r • x = f r • x := fun _ _ => rfl
    have e2 : Finsupp.linearCombination R (fun c => ModeAlg.mode D' c (m + n)) (D.lin a b) =
        Finsupp.linearCombination S (fun c => ModeAlg.mode D' c (m + n)) (D'.lin a b) := by
      rw [h.lin, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply,
        Finsupp.sum_mapRange_index (h := fun i a => a • ModeAlg.mode D' i (m + n)) fun c => zero_smul S _]
      rfl
    have e3 : ∀ r : R, algebraMap R D'.ModeAlg r = algebraMap S D'.ModeAlg (f r) := fun _ => rfl
    rw [e1, e2, e3, map_koszulSign, ← h.const, ← h.par]
    exact ModeAlg.mode_mul D' a b m n).toRingHom

/-- The values on the modes. -/
private theorem modeMap_mode (a : G) (m : ℤ) : modeMap h (ModeAlg.mode D a m) = ModeAlg.mode D' a m :=
  letI := Algebra.compHom D'.ModeAlg f
  ModeAlg.lift_mode _ a m

/-- The values on the scalars. -/
private theorem modeMap_algebraMap (r : R) : modeMap h (algebraMap R _ r) = algebraMap S _ (f r) :=
  letI := Algebra.compHom D'.ModeAlg f
  AlgHom.commutes (ModeAlg.lift (D := D) (f := fun a m => ModeAlg.mode D' a m) _) r

/-- The homomorphism between the mode algebras is semilinear. -/
private theorem modeMap_smul (r : R) (u : D.ModeAlg) : modeMap h (r • u) = f r • modeMap h u := by
  rw [Algebra.smul_def, map_mul, modeMap_algebraMap, Algebra.smul_def]

/-- The left ideal generated by the annihilation operators is mapped to the corresponding ideal. -/
private theorem modeMap_mem {u : D.ModeAlg} (hu : u ∈ vacIdeal D) : modeMap h u ∈ vacIdeal D' := by
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨a, m, hm, rfl⟩ := hx; rw [modeMap_mode]; exact mode_mem_vacIdeal D' a hm
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [smul_eq_mul, map_mul]; exact (vacIdeal D').smul_mem _ hx

end Data

namespace Voa

section BaseChange

variable {R S G : Type*} [CommRing R] [CommRing S] {f : R →+* S} {D : LinearOPE R G} {D' : LinearOPE S G}
  (h : IsBaseChangeOf f D D')

/-- **Base change**: the map `D.Voa → D'.Voa` that is semilinear over `f` and maps words to words. -/
def baseChange : D.Voa →ₛₗ[f] D'.Voa where
  toFun := (vacIdeal D).mapQ (vacIdeal D') (modeMap h).toSemilinearMap fun _ hu => by exact modeMap_mem h hu
  map_add' u v := map_add _ u v
  map_smul' r v := by
    obtain ⟨u, rfl⟩ := mk_surjective D v
    exact congrArg (mk D') (modeMap_smul h r u)

/-- The base change of `u|0⟩` for an element `u` of the mode algebra. -/
private theorem baseChange_mk (u : D.ModeAlg) : baseChange h (mk D u) = mk D' (modeMap h u) := rfl

/-- The base change maps the vacuum to the vacuum. -/
theorem baseChange_vac : baseChange h (vac D) = vac D' := by rw [vac, baseChange_mk, map_one]; rfl

/-- The base change commutes with the modes of the generators. -/
theorem baseChange_op (a : G) (m : ℤ) (v : D.Voa) : baseChange h (op D a m v) = op D' a m (baseChange h v) := by
  obtain ⟨u, rfl⟩ := mk_surjective D v
  rw [op, act_mk, baseChange_mk, map_mul, modeMap_mode, baseChange_mk]
  rfl

/-- The base change maps the generators to the generators. -/
theorem baseChange_gen (a : G) : baseChange h (gen D a) = gen D' a := by
  rw [gen, baseChange_op, baseChange_vac]; rfl

/-- The base change maps words to words. -/
theorem baseChange_word (l : List (G × ℤ)) : baseChange h (word D l) = word D' l := by
  induction l with
  | nil => exact baseChange_vac h
  | cons x l ih => exact (baseChange_op h _ _ _).trans (congrArg _ ih)

/-- The base change of a word has the parity of the word. -/
private theorem baseChange_word_homog [Algebra ℚ S] (l : List (G × ℤ)) :
    proj (𝕜 := S) (wordPar D l) (baseChange h (word D l)) = baseChange h (word D l) := by
  rw [baseChange_word, show wordPar D l = wordPar D' l by rw [wordPar, wordPar, h.par], word_homog]

variable [Algebra ℚ R] [Algebra ℚ S]

/-- **The base change preserves the vacuum and all products.** -/
theorem baseChange_isSemilinearHom : IsSemilinearHom (baseChange h) := by
  refine ⟨baseChange_vac h, fun n x y => ?_⟩
  have hx : x ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ c ∈ l, c.2 < 0) ∧ v = word D l} :=
    span_word D ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add x x' _ _ hx hx' => simp only [map_add, LinearMap.add_apply, hx, hx']
  | smul c x _ hx => simp only [map_smul, map_smulₛₗ, LinearMap.smul_apply, hx]
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    induction l generalizing n y with
    | nil =>
      rw [word_nil, baseChange_vac, ← vac_eq, ← vac_eq]
      by_cases hn : n = -1
      · rw [hn, vac_neg_one, vac_neg_one]
      · rw [vac_prod_ne _ _ hn, vac_prod_ne _ _ hn, map_zero]
    | cons c l ih =>
      -- the iterate formula reduces the statement to the shorter word
      have h1 := word_homog D l
      have h2 := baseChange_word_homog h l
      have h3 := gen_homog D' c.1
      rw [h.par] at h3
      rw [word_cons, baseChange_op, ← prod_gen, ← prod_gen,
        borcherds_iterate (𝕜 := R) _ _ _ (gen_homog D c.1) h1, borcherds_iterate (𝕜 := S) _ _ _ h3 h2,
        map_finiteSum_add (baseChange h)]
      · refine finiteSum_congr fun j => ?_
        rw [map_smulₛₗ, map_sub, map_smulₛₗ, prod_gen, prod_gen, prod_gen, prod_gen, baseChange_op, ih, ih,
          baseChange_op, map_mul, map_mul, map_pow, map_neg, map_one, map_genChoose, map_intCast, map_intSign,
          map_koszulSign]
      · obtain ⟨N, hN⟩ := truncation (𝕜 := R) (word D l) y
        obtain ⟨M, hM⟩ := truncation (𝕜 := R) (gen D c.1) y
        exact ⟨max ((N : ℤ) - n).toNat M, fun j hj => by
          rw [hN _ (by omega), hM _ (by omega), map_zero, map_zero, smul_zero, sub_zero, smul_zero]⟩

/-- The base change preserves the parity. -/
theorem baseChange_proj (q : Parity) (x : D.Voa) :
    baseChange h (proj (𝕜 := R) q x) = proj (𝕜 := S) q (baseChange h x) := by
  have hx : x ∈ Submodule.span R {v | ∃ l : List (G × ℤ), (∀ c ∈ l, c.2 < 0) ∧ v = word D l} :=
    span_word D ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | zero => simp only [map_zero]
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul c x _ hx => simp only [map_smul, map_smulₛₗ, hx]
  | mem x hx =>
    obtain ⟨l, -, rfl⟩ := hx
    by_cases hq : q = wordPar D l
    · rw [hq, word_homog, baseChange_word_homog]
    · rw [proj_eq_zero_of_homog hq (word_homog D l), map_zero, proj_eq_zero_of_homog hq (baseChange_word_homog h l)]

end BaseChange

end Voa

end LinearOPE

/-! ### Semicontinuity of the rank -/

section Rank

variable {R K F ι : Type*} [CommRing R] [Field K] [Field F] {k : ℕ}

/-- A matrix with `k` linearly independent rows has a minor of size `k` that is not zero. -/
theorem exists_minor_ne_zero {c : Fin k → ι →₀ K} (hc : LinearIndependent K c) :
    ∃ s : Fin k → ι, (Matrix.of fun i j => c i (s j)).det ≠ 0 := by
  -- the columns are linear forms, and a common zero of them is a relation between the rows
  obtain ⟨s, hs⟩ := VertexAlgebraTools.exists_det_ne_zero (fun l i => c i l) fun x hx => funext fun i => by
    refine linearIndependent_iff'.mp hc Finset.univ x (Finsupp.ext fun l => ?_) i (Finset.mem_univ i)
    rw [Finsupp.finsetSum_apply, Finsupp.zero_apply, ← hx l]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  exact ⟨s, by rwa [← Matrix.det_transpose]⟩

/-- Consider `k` rows with entries in a ring `R` that is contained in the field `F`. If their images over the field
`K` are linearly independent, then so are the rows over `F`: the same minor is not zero. -/
private theorem linearIndependent_mapRange {c : Fin k → ι →₀ R} (f : R →+* K) {g : R →+* F} (hg : Function.Injective g)
    (hc : LinearIndependent K fun i => (c i).mapRange f (map_zero f)) :
    LinearIndependent F fun i => (c i).mapRange g (map_zero g) := by
  obtain ⟨s, hs⟩ := exists_minor_ne_zero hc
  let A : Matrix (Fin k) (Fin k) R := Matrix.of fun i j => c i (s j)
  have h1 : f A.det ≠ 0 := by rw [RingHom.map_det]; exact hs
  have h2 : (g.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact fun h => h1 (by rw [hg (h.trans (map_zero g).symm), map_zero])
  exact .of_comp (LinearMap.pi fun j => Finsupp.lapply (s j)) (Matrix.linearIndependent_rows_of_det_ne_zero h2)

/-- **Semicontinuity of the rank.** Let `Φ : M → V` and `Ψ : M → W` be semilinear maps from a module over `R` to vector
spaces over the fields `K` and `F`, where `R` is contained in `F`. Let `b` span `M`, and let the images of `b` in `W` be
linearly independent. If the images of `u₁, …, u_k` in `V` are linearly independent, then so are the images in `W`. -/
theorem linearIndependent_of_semilinear {M V W : Type*} [AddCommGroup M] [Module R M] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module F W] {f : R →+* K} {g : R →+* F} (hg : Function.Injective g) (Φ : M →ₛₗ[f] V)
    (Ψ : M →ₛₗ[g] W) {b : ι → M} (hb : ⊤ ≤ Submodule.span R (Set.range b)) (hΨ : LinearIndependent F fun i => Ψ (b i))
    {u : Fin k → M} (hu : LinearIndependent K fun i => Φ (u i)) : LinearIndependent F fun i => Ψ (u i) := by
  -- the coordinates of the vectors `u i`
  have h1 : ∀ i, ∃ c : ι →₀ R, Finsupp.linearCombination R b c = u i := fun i =>
    (Finsupp.mem_span_range_iff_exists_finsupp.mp (hb (Submodule.mem_top (x := u i)))).imp fun c hc => hc
  choose c hc using h1
  have h2 : (fun i => Φ (u i)) =
      Finsupp.linearCombination K (fun l => Φ (b l)) ∘ fun i => (c i).mapRange f (map_zero f) :=
    funext fun i => by rw [← hc, map_linComb_semilinear]; rfl
  have h3 : (fun i => Ψ (u i)) =
      Finsupp.linearCombination F (fun l => Ψ (b l)) ∘ fun i => (c i).mapRange g (map_zero g) :=
    funext fun i => by rw [← hc, map_linComb_semilinear]; rfl
  rw [h2] at hu
  rw [h3]
  exact (linearIndependent_mapRange f hg (.of_comp _ hu)).map' _ (LinearMap.ker_eq_bot.mpr hΨ)

end Rank

namespace LinearOPE

/-- **Semicontinuity of the rank for vertex superalgebras.** Let `D` be a list of operator products over `R`, and let
`D'` be its base change to a field `F` that contains `R`. Let both lists satisfy skew-symmetry and the Jacobi identity.
Let `Φ` be a map from `D.Voa` to a vector space over a field `K` that is semilinear over a homomorphism `R → K`. If the
images of `u₁, …, u_k` under `Φ` are linearly independent, then the images in `D'.Voa` are linearly independent. -/
theorem linearIndependent_baseChange {R K F G V : Type*} [CommRing R] [Algebra ℚ R] [Field K] [Field F] [Algebra ℚ F]
    {f : R →+* K} {g : R →+* F} (hg : Function.Injective g) {D : LinearOPE R G} {D' : LinearOPE F G} (hD : IsLie D)
    (hD' : IsLie D') (h : IsBaseChangeOf g D D') [AddCommGroup V] [Module K V] (Φ : D.Voa →ₛₗ[f] V) {k : ℕ}
    {u : Fin k → D.Voa} (hu : LinearIndependent K fun i => Φ (u i)) :
    LinearIndependent F fun i => Voa.baseChange h (u i) := by
  let : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  refine linearIndependent_of_semilinear hg Φ (Voa.baseChange h) (span_normalWord hD) ?_ hu
  -- the ordered words are the same over both rings
  have e : ∀ l : NormalWord hD, IsNormal hD' l.1 := fun l => by
    have h1 := (isNormal_iff hD l.1).mp l.2.2
    rw [← h.par] at h1
    exact (isNormal_iff hD' l.1).mpr h1
  simp only [lword_eq_word, Voa.baseChange_word]
  simp only [← lword_eq_word]
  exact (linearIndependent_normalWord hD').comp (fun l : NormalWord hD => (⟨l.1, l.2.1, e l⟩ : NormalWord hD'))
    fun l l' hl => Subtype.ext (congrArg (fun x => x.1) hl)

end LinearOPE

end VertexAlgebraTools

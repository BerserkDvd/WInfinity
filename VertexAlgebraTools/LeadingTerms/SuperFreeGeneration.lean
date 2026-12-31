module

public import VertexAlgebraTools.LeadingTerms.Symbols
public import VertexAlgebraTools.Basic.Words

import VertexAlgebraTools.LeadingTerms.RelativeRanks
import VertexAlgebraTools.LeadingTerms.Products
import VertexAlgebraTools.OperatorProducts.WordLengths
import VertexAlgebraTools.Basic.WeightedWords
import Mathlib.Tactic.Abel

/-!
# Free generation for vertex superalgebras

Let `D` be a list of operator products that satisfies skew-symmetry and the Jacobi identity (`IsLie D`), and let `uᵢ` be
vectors of the vertex superalgebra `Voa D` that are even or odd, for example polynomials in currents and their
derivatives. **When are the words in the `uᵢ` and their derivatives linearly independent?** If they also span a
subalgebra, then the `uᵢ` generate it freely.

A letter `(i, r)` stands for the derivative `∂ʳuᵢ/r!`, and a list `l` of letters gives the word `modeWord R u l`. The
statements are about words with different multisets of letters in which every odd letter occurs at most once. The order
of the letters in every word is arbitrary. For a list `l` the condition on the odd letters says that two equal letters
at different places are even: `l.Pairwise fun x y => x = y → (the parity of x) = even`. For the multiset of the letters
this is the predicate `OddNodup` of `VertexAlgebraTools.Basic.WeightedWords`.

*Leading terms.* Give every generator of `Voa D` a rank (`IsRank`), for example the rank one (`isRank_one`). Up to
vectors of smaller rank the creation operators supercommute. So the leading term of a vector is a polynomial in
supercommuting variables, which are the generators and their derivatives. These polynomials form the algebra
`SymbolAlgebra`, and the leading terms are linear maps `σ k`, one for every rank `k` (`IsSymbol`). They exist because of
the Jacobi identity (`exists_isSymbol`).

* `symbol_modeWord`: **the leading term of a word** in the `uᵢ` is the same word in their leading terms. So words in the
  `uᵢ` are linearly independent, if the same words in the leading terms are (`linearIndependent_modeWord_of_symbol`).
* `linearIndependent_modeWord_gen`: words in the generators of `Voa D` are linearly independent.
* `degGE R par k`: the polynomials without terms of degree smaller than `k`. The degree of a word is the number of its
  letters. The degrees add up in products (`prod_mem_degGE`).
* `injective_of_linear_part`: **a criterion for injectivity.** Let an endomorphism of the algebra of polynomials map
  every variable `a` to `c_a + a + (terms of degree at least two)` with a number `c_a`. Then it is injective.
* `linearIndependent_modeWord_of_symbol_linear_part`: **a criterion for free generation.** Let `Pᵢ` be the leading term
  of `uᵢ`, and let `zᵢ` be supercommuting variables of the parities of the `uᵢ`. Suppose that there is a homomorphism
  `F` of the algebras of polynomials with `F(Pᵢ) = cᵢ + zᵢ + (terms of degree at least two)` for all `i`. Then the words
  in the `uᵢ` are linearly independent. If the `uᵢ` themselves are polynomials, there is no need for leading terms
  (`linearIndependent_modeWord_of_linear_part`).

*How to find `F`.* Vectors with the parities of the variables define a homomorphism (`hasOPE_commOPE`,
`HasOPE.lift`). If the linear parts of the `Pᵢ` are linear forms in the variables, and a linear substitution maps them
to the `zᵢ`, then `F` can be this substitution (`letterHom`). Otherwise one can try another point, that is, one adds
constants to the even variables. For example `P = aa` has no linear part, but `F(a) = 1 + z/2` gives
`F(P) = 1 + z + zz/4`.

*Proofs.* For the criterion for injectivity one removes the constants by a translation, which is an automorphism. Then
the endomorphism does not change the terms of the lowest degree of a polynomial, so the kernel is zero. For the
criterion for free generation consider the homomorphism with `zᵢ ↦ F(Pᵢ)`. It is injective, and it maps every word in
the `zᵢ` to the image under `F` of the same word in the `Pᵢ`. Finally, the words in the variables `zᵢ` are, up to signs,
vectors of the basis of Poincaré, Birkhoff and Witt (`basis`).

The base ring is any commutative `ℚ`-algebra. For even vectors `uᵢ` the file
`VertexAlgebraTools.LeadingTerms.FreeGeneration` has a criterion in terms of ordinary polynomials.

*Source.* For even generators the argument with leading terms occurs in the proof of Corollary 4.9 of Lian and Linshaw,
arXiv:math/0605174.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra LinearOPE

variable {R G : Type*} [CommRing R] [Algebra ℚ R] {par : G → Parity}

/-! ### The degree of polynomials in supercommuting variables -/

section Degree

variable (R par) in
/-- **The polynomials without terms of degree smaller than `k`** in supercommuting variables of the parities `par` and
their derivatives: the span of the words with at least `k` letters. -/
def degGE (k : ℕ) : Submodule R (SymbolAlgebra R par) :=
  Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ k ≤ l.length ∧ v = Voa.word (commOPE R par) l}

/-- A word with at least `k` letters has no terms of degree smaller than `k`. -/
theorem word_mem_degGE {k : ℕ} {l : List (G × ℤ)} (hl : ∀ x ∈ l, x.2 < 0) (hk : k ≤ l.length) :
    Voa.word (commOPE R par) l ∈ degGE R par k := Submodule.subset_span ⟨l, hl, hk, rfl⟩

/-- The variables have no constant term. -/
theorem gen_mem_degGE (a : G) : Voa.gen (commOPE R par) a ∈ degGE R par 1 :=
  word_mem_degGE (l := [(a, -1)]) (by simp) le_rfl

/-- The spaces `degGE R par k` decrease with `k`. -/
theorem degGE_anti : Antitone (degGE R par) := fun _ _ h =>
  Submodule.span_mono fun _ ⟨l, hl, hk, hv⟩ => ⟨l, hl, h.trans hk, hv⟩

/-- Every polynomial belongs to `degGE R par 0`. -/
theorem degGE_zero : degGE R par 0 = ⊤ := top_unique <| by
  rw [← Voa.span_word]
  exact Submodule.span_mono fun _ ⟨l, hl, hv⟩ => ⟨l, hl, Nat.zero_le _, hv⟩

/-- A creation operator raises the degree by one. -/
private theorem op_mem_degGE (a : G) {m : ℤ} (hm : m < 0) {k : ℕ} {v : SymbolAlgebra R par} (hv : v ∈ degGE R par k) :
    Voa.op _ a m v ∈ degGE R par (k + 1) := by
  refine (Submodule.span_le (p := (degGE R par (k + 1)).comap (Voa.op (commOPE R par) a m))).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  exact word_mem_degGE (l := (a, m) :: l) (List.forall_mem_cons.mpr ⟨hm, hl⟩) (Nat.succ_le_succ hk)

/-- **The degrees add up in products** `x₍ₙ₎y`. -/
theorem prod_mem_degGE {j k : ℕ} {x y : SymbolAlgebra R par} (hx : x ∈ degGE R par j) (hy : y ∈ degGE R par k)
    (n : ℤ) : prod (𝕜 := R) n x y ∈ degGE R par (j + k) := by
  -- for a word `x` by induction on the length, with the iterate formula
  have key : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) → ∀ n : ℤ,
      prod (𝕜 := R) n (Voa.word (commOPE R par) l) y ∈ degGE R par (l.length + k) := by
    intro l
    induction l with
    | nil =>
      intro _ n
      rw [Voa.word_nil, ← Voa.vac_eq, List.length_nil, zero_add]
      by_cases hn : n = -1
      · rwa [hn, vac_neg_one]
      · rw [vac_prod_ne n y hn]; exact zero_mem _
    | cons x l ih =>
      intro hl n
      obtain ⟨hx, hl'⟩ := List.forall_mem_cons.mp hl
      rw [Voa.word_cons, ← Voa.prod_gen, borcherds_iterate (𝕜 := R) y x.2 n (Voa.gen_homog _ x.1) (Voa.word_homog _ l)]
      refine finiteSum_mem _ fun t => Submodule.smul_mem _ _ ?_
      rw [prod_nonneg_eq_zero _ y (Int.natCast_nonneg t), map_zero, smul_zero, sub_zero, Voa.prod_gen, List.length_cons,
        Nat.add_right_comm]
      exact op_mem_degGE _ (by omega) (ih hl' _)
  refine (Submodule.span_le (p := (degGE R par (j + k)).comap ((prod (𝕜 := R) n).flip y))).mpr ?_ hx
  rintro _ ⟨l, hl, hj, rfl⟩
  exact degGE_anti (Nat.add_le_add_right hj k) (key l hl n)

/-- A homomorphism that maps the variables to polynomials without constant term does not lower the degree. -/
theorem map_mem_degGE {G' : Type*} {par' : G' → Parity}
    {F : VertexAlgHom R (SymbolAlgebra R par) (SymbolAlgebra R par')} (hF : ∀ a, F (Voa.gen _ a) ∈ degGE R par' 1)
    {k : ℕ} {v : SymbolAlgebra R par} (hv : v ∈ degGE R par k) : F v ∈ degGE R par' k := by
  refine (Submodule.span_le (p := (degGE R par' k).comap F.toLinearMap)).mpr ?_ hv
  rintro _ ⟨l, -, hk, rfl⟩
  refine degGE_anti hk (?_ : F (Voa.word _ l) ∈ degGE R par' l.length)
  clear hk
  induction l with
  | nil => rw [List.length_nil, degGE_zero]; exact Submodule.mem_top
  | cons x l ih =>
    rw [Voa.word_cons, ← Voa.prod_gen, F.map_prod, List.length_cons, add_comm]
    exact prod_mem_degGE (hF x.1) ih x.2

/-- Only the polynomial zero has no terms of any degree. -/
theorem eq_zero_of_mem_degGE {v : SymbolAlgebra R par} (h : ∀ k, v ∈ degGE R par k) : v = 0 := by
  obtain ⟨N, hN⟩ := exists_mem_wordSpanLE (commOPE R par) v
  -- the projection to the terms of degree at most `N`
  obtain ⟨T, hT⟩ := exists_diagonal (R := R) (par := par) fun m => if m.card ≤ N then 1 else 0
  have h1 : wordSpanLE (commOPE R par) N ≤ LinearMap.eqLocus T LinearMap.id := Submodule.span_le.mpr <| by
    rintro _ ⟨l, hl, hk, rfl⟩
    exact (hT l hl).trans (by rw [ite_eq_left (by simpa using hk), one_smul]; rfl)
  have h2 : degGE R par (N + 1) ≤ LinearMap.ker T := Submodule.span_le.mpr <| by
    rintro _ ⟨l, hl, hk, rfl⟩
    exact (hT l hl).trans (by rw [ite_eq_right (by simpa using hk), zero_smul])
  exact (h1 hN).symm.trans (h2 (h _))

end Degree

/-! ### A criterion for injectivity -/

section Injective

/-- Vectors `f i` of the parities `q i` in an algebra of polynomials have regular operator products. So they define a
homomorphism from the polynomials in supercommuting variables `zᵢ` of these parities with `zᵢ ↦ f i`
(`HasOPE.lift`). -/
theorem hasOPE_commOPE {ι : Type*} {q : ι → Parity} {f : ι → SymbolAlgebra R par}
    (hf : ∀ i, proj (𝕜 := R) (q i) (f i) = f i) : HasOPE (commOPE R q) f where
  homog := hf
  zero i j := by
    rw [prod_nonneg_eq_zero _ _ le_rfl, show (commOPE R q).lin i j = 0 from rfl, map_zero, zero_add]
    exact (zero_smul R _).symm
  one i j := (prod_nonneg_eq_zero _ _ zero_le_one).trans (zero_smul R _).symm
  ge_two i j n hn := prod_nonneg_eq_zero _ _ (by omega)

variable {Φ : VertexAlgHom R (SymbolAlgebra R par) (SymbolAlgebra R par)}

/-- An endomorphism that changes the variables by terms of degree at least two is injective. -/
private theorem injective_aux (h : ∀ a, Φ (Voa.gen _ a) - Voa.gen _ a ∈ degGE R par 2) : Function.Injective Φ := by
  have h0 : ∀ a, Φ (Voa.gen _ a) ∈ degGE R par 1 := fun a =>
    (Submodule.sub_mem_iff_left _ (gen_mem_degGE a)).mp (degGE_anti one_le_two (h a))
  -- a word with `k` letters changes by terms of degree at least `k + 1`
  have h1 : ∀ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) →
      Φ (Voa.word _ l) - Voa.word _ l ∈ degGE R par (l.length + 1) := by
    intro l
    induction l with
    | nil => intro _; rw [Voa.word_nil, ← Voa.vac_eq, Φ.map_vac, sub_self]; exact zero_mem _
    | cons x l ih =>
      intro hl
      obtain ⟨-, hl'⟩ := List.forall_mem_cons.mp hl
      have h2 := add_mem (prod_mem_degGE (h x.1) (map_mem_degGE h0 (word_mem_degGE hl' le_rfl)) x.2)
        (degGE_anti (by omega) (prod_mem_degGE (gen_mem_degGE x.1) (ih hl') x.2))
      refine (congrArg (· ∈ degGE R par _) ?_).mp (degGE_anti (by rw [List.length_cons]; omega) h2)
      rw [Voa.word_cons, ← Voa.prod_gen, Φ.map_prod, map_sub, map_sub, LinearMap.sub_apply]
      abel
  have h2 : ∀ (k : ℕ) (v : SymbolAlgebra R par), v ∈ degGE R par k → Φ v - v ∈ degGE R par (k + 1) := fun k v hv => by
    refine (Submodule.span_le (p := (degGE R par (k + 1)).comap (Φ.toLinearMap - LinearMap.id))).mpr ?_ hv
    rintro _ ⟨l, hl, hk, rfl⟩
    exact degGE_anti (Nat.succ_le_succ hk) (h1 l hl)
  -- so a polynomial in the kernel has no terms of degree smaller than `k`, for every `k`
  refine (injective_iff_map_eq_zero Φ).mpr fun v hv => eq_zero_of_mem_degGE fun k => ?_
  induction k with
  | zero => rw [degGE_zero]; exact Submodule.mem_top
  | succ k ih => simpa [hv] using h2 k v ih

/-- **Endomorphisms with the identity as linear part.** An endomorphism of the algebra of polynomials in supercommuting
variables and their derivatives is injective, if it maps every variable `a` to the sum of a constant, the variable `a`
and terms of degree at least two. -/
theorem injective_of_linear_part
    (h : ∀ a, ∃ c : R, Φ (Voa.gen _ a) - c • vac (𝕜 := R) - Voa.gen _ a ∈ degGE R par 2) : Function.Injective Φ := by
  choose c hc using h
  have hg : ∀ a, proj (𝕜 := R) (par a) (Voa.gen (commOPE R par) a) = Voa.gen _ a := Voa.gen_homog _
  -- the constants, which are zero for odd variables
  let v : G → SymbolAlgebra R par := fun a => proj (𝕜 := R) (par a) (c a • vac (𝕜 := R))
  have hv : ∀ (F : VertexAlgHom R (SymbolAlgebra R par) (SymbolAlgebra R par)) a, F (v a) = v a := fun F a => by
    rw [F.map_proj, map_smul, F.map_vac]
  -- the translations of the variables
  have ht : ∀ r : R, HasOPE (commOPE R par) fun a => Voa.gen (commOPE R par) a + r • v a := fun r =>
    hasOPE_commOPE fun a => by rw [map_add, map_smul, proj_self, hg]
  have h1 : ∀ x, (ht (-1)).lift ((ht 1).lift x) = x := fun x =>
    congrArg (fun F : VertexAlgHom R _ _ => F x) (Voa.hom_ext (f := (ht (-1)).lift.comp (ht 1).lift)
      (g := VertexAlgHom.id _) fun a => by
        change (ht (-1)).lift ((ht 1).lift _) = Voa.gen _ a
        rw [HasOPE.lift_gen, map_add, HasOPE.lift_gen, map_smul, hv, one_smul, neg_one_smul, neg_add_cancel_right])
  have h2 : Function.Injective (Φ.comp (ht (-1)).lift) := injective_aux fun a => by
    have h3 := proj_mem_span (R := R) (by rintro _ ⟨l, -, -, rfl⟩; exact ⟨_, Voa.word_homog _ l⟩) (par a) (hc a)
    rw [map_sub, map_sub, ← Φ.map_proj, hg] at h3
    change Φ ((ht (-1)).lift _) - _ ∈ _
    rwa [HasOPE.lift_gen, map_add, map_smul, hv, neg_one_smul, ← sub_eq_add_neg]
  intro x y hxy
  rw [← h1 x, ← h1 y] at hxy ⊢
  exact congrArg _ (h2 hxy)

end Injective

/-! ### Leading terms of words -/

section Leading

variable {D : LinearOPE R G} {ρ : G → ℕ} {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par}

/-- The leading term of the even part of a vector is the even part of its leading term, and similarly for the odd
part. -/
theorem symbol_proj (hσ : IsSymbol D ρ σ) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ (k + 1)) (q : Parity) :
    σ k (proj (𝕜 := R) q v) = proj (𝕜 := R) q (σ k v) := by
  refine hσ.eq_of_word (f := σ k ∘ₗ proj (𝕜 := R) q) (g := proj (𝕜 := R) q) (fun v hv => hσ.low k _ (proj_mem_span
    (by rintro _ ⟨l, -, -, rfl⟩; exact ⟨_, Voa.word_homog D l⟩) q hv)) (fun l hl hk => ?_) hv
  subst hk
  rw [LinearMap.comp_apply]
  by_cases h : q = Voa.wordPar D l
  · rw [h, Voa.word_homog, hσ.word_homog hl]
  · rw [proj_eq_zero_of_homog h (Voa.word_homog D l), map_zero, proj_eq_zero_of_homog h (hσ.word_homog hl)]

/-- **The leading term of a word.** Let the vectors `uᵢ` have the rank at most `dᵢ`. Then the rank of a word in the `uᵢ`
and their derivatives is at most the sum of the numbers `dᵢ` of its letters, and its leading term is the same word in
the leading terms of the `uᵢ`. -/
theorem symbol_modeWord (hρ : IsRank D ρ) (hσ : IsSymbol D ρ σ) {ι : Type*} {u : ι → D.Voa} {d : ι → ℕ}
    {l : List (ι × ℕ)} (hu : ∀ x ∈ l, u x.1 ∈ rankLT D ρ (d x.1 + 1)) :
    modeWord R u l ∈ rankLT D ρ ((l.map fun x => d x.1).sum + 1) ∧
      σ (l.map fun x => d x.1).sum (modeWord R u l) = modeWord R (fun i => σ (d i) (u i)) l := by
  induction l with
  | nil => exact ⟨word_mem_rankLT (l := []) (by simp) Nat.zero_lt_one, hσ.vac⟩
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.forall_mem_cons.mp hu
    rw [modeWord_cons, List.map_cons, List.sum_cons, modeWord_cons]
    exact ⟨rankLT_mono (by omega) (prod_mem_rankLT hρ hx (ih hl).1 _), by rw [hσ.prod hρ hx (ih hl).1, (ih hl).2]⟩

/-- **Independence from leading terms.** Let the vectors `uᵢ` have the rank at most `dᵢ`. If some words in the leading
terms of the `uᵢ` and their derivatives are linearly independent, then so are the same words in the `uᵢ`. -/
theorem linearIndependent_modeWord_of_symbol (hρ : IsRank D ρ) (hσ : IsSymbol D ρ σ) {ι κ : Type*} {u : ι → D.Voa}
    {d : ι → ℕ} {l : κ → List (ι × ℕ)} (hu : ∀ k, ∀ x ∈ l k, u x.1 ∈ rankLT D ρ (d x.1 + 1))
    (hl : LinearIndependent R fun k => modeWord R (fun i => σ (d i) (u i)) (l k)) :
    LinearIndependent R fun k => modeWord R u (l k) := by
  refine linearIndependent_of_leading (fun k => ((l k).map fun x => d x.1).sum) σ (fun k n hn => ?_) fun n =>
    (hl.linearIndepOn _).congr fun k hk => ?_
  · exact hσ.low n _ (rankLT_mono hn (symbol_modeWord hρ hσ (hu k)).1)
  · subst hk
    exact (symbol_modeWord hρ hσ (hu k)).2.symm

end Leading

/-! ### Words in the generators -/

section Generators

/-- The theorem on words in the generators for supercommuting variables. -/
private theorem linearIndependent_modeWord_comm {κ : Type*} {l : κ → List (G × ℕ)}
    (hodd : ∀ k, (l k).Pairwise fun x y => x = y → par x.1 = Parity.even)
    (hl : Function.Injective fun k => (l k : Multiset (G × ℕ))) :
    LinearIndependent R fun k => modeWord R (Voa.gen (commOPE R par)) (l k) := by
  classical
  let _ : LinearOrder G := WellOrderingRel.isWellOrder.linearOrder
  have h := commOPE_isLie (R := R) par
  let e : G × ℕ → Letter G := fun x => letter x.1 (-1 - (x.2 : ℤ))
  have he : Function.Injective e := fun x y hxy => by
    have h1 : -1 - (x.2 : ℤ) = -1 - (y.2 : ℤ) := congrArg (fun z => (ofLex z).1) hxy
    exact Prod.ext (congrArg (fun z => (ofLex z).2) hxy) (by omega)
  have hw : ∀ l : List (G × ℕ), modeWord R (Voa.gen (commOPE R par)) l =
      Voa.word _ ((l.map e).map fun x => ((ofLex x).2, (ofLex x).1)) := fun l => by
    induction l with
    | nil => rfl
    | cons x l ih => rw [modeWord_cons, ih, Voa.prod_gen]; rfl
  -- up to a sign every word is the ordered word with the same letters, which is a vector of the basis
  have key : ∀ k, ∃ (L : NormalWord h) (ε : Rˣ), (L.1 : Multiset (Letter G)) = (l k : Multiset (G × ℕ)).map e ∧
      modeWord R (Voa.gen (commOPE R par)) (l k) = ε • basis h L := fun k => by
    let L := ((l k).map e).insertionSort (· ≤ ·)
    have hp : L.Perm ((l k).map e) := List.perm_insertionSort _ _
    have hneg : ∀ x ∈ L, (ofLex x).1 < 0 := fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp (hp.mem_iff.mp hx)
      change -1 - (y.2 : ℤ) < 0
      omega
    have h1 : L.Pairwise fun x y => x = y → par (ofLex x).2 = Parity.even :=
      (hp.pairwise_iff fun {x y} hxy e => by rw [e]; exact hxy e.symm).mpr
        (List.pairwise_map.mpr ((hodd k).imp fun hxy e => hxy (he e)))
    have hn : IsNormal h L := (isNormal_iff h L).mpr <| List.Pairwise.isChain <|
      ((List.pairwise_insertionSort (· ≤ ·) _).and h1).imp fun {x y} hxy => by
        rintro (h2 | ⟨h2, h3⟩)
        · exact absurd hxy.1 (not_le.mpr h2)
        · exact Parity.noConfusion ((hxy.2 h2).symm.trans h3)
    obtain ⟨ε, h2, -, h3⟩ := word_sub_smul_mem_rankLT (commOPE_isRank (R := R) par fun _ => 0)
      (hp.map fun x => ((ofLex x).2, (ofLex x).1)).symm fun x hx => by
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        exact hneg y (hp.mem_iff.mpr hy)
    let L' : NormalWord h := ⟨L, hneg, hn⟩
    refine ⟨L', ⟨ε, ε, h2, h2⟩, Multiset.coe_eq_coe.mpr hp, ?_⟩
    rw [hw, show basis h L' = Voa.word _ _ from (basis_apply h L').trans (lword_eq_word L)]
    exact h3
  choose L ε h1 h2 using key
  rw [funext h2]
  exact ((basis h).linearIndependent.comp L fun k k' hk => hl (Multiset.map_injective he (by
    dsimp only; rw [← h1, ← h1, hk]))).units_smul ε

/-- **Words in the generators.** Let `D` satisfy skew-symmetry and the Jacobi identity. Words in the generators of
`Voa D` and their derivatives with different multisets of letters are linearly independent, if every odd letter occurs
at most once. The order of the letters in every word is arbitrary. -/
theorem linearIndependent_modeWord_gen {D : LinearOPE R G} (h : IsLie D) {κ : Type*} {l : κ → List (G × ℕ)}
    (hodd : ∀ k, (l k).Pairwise fun x y => x = y → D.par x.1 = Parity.even)
    (hl : Function.Injective fun k => (l k : Multiset (G × ℕ))) :
    LinearIndependent R fun k => modeWord R (Voa.gen D) (l k) := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol h isRank_one
  refine linearIndependent_modeWord_of_symbol isRank_one hσ (u := Voa.gen D) (d := fun _ => 1)
    (fun k x _ => word_mem_rankLT (l := [(x.1, -1)]) (by simp) (by simp)) ?_
  rw [show (fun a => σ 1 (Voa.gen D a)) = Voa.gen _ from funext fun a => hσ.word [(a, -1)] (by simp)]
  exact linearIndependent_modeWord_comm hodd hl

end Generators

/-! ### Free generation from linear parts -/

section Free

variable {ι κ : Type*} {q : ι → Parity} {s : Set ι} {l : κ → List (ι × ℕ)}

/-- **Free generation in an algebra of polynomials.** Let `x i`, `i ∈ s`, be polynomials of the parities `q i` in
supercommuting variables and their derivatives. Suppose that a homomorphism `F` to the polynomials in supercommuting
variables `zᵢ` of the parities `q i` maps every `x i` to the sum of a constant, the variable `zᵢ` and terms of degree at
least two. Then words in the `x i` and their derivatives with different multisets of letters are linearly independent,
if every odd letter occurs at most once. -/
theorem linearIndependent_modeWord_of_linear_part {x : ι → SymbolAlgebra R par}
    (hx : ∀ i ∈ s, proj (𝕜 := R) (q i) (x i) = x i) (F : VertexAlgHom R (SymbolAlgebra R par) (SymbolAlgebra R q))
    (hF : ∀ i ∈ s, ∃ c : R, F (x i) - c • vac (𝕜 := R) - Voa.gen _ i ∈ degGE R q 2)
    (hs : ∀ k, ∀ y ∈ l k, y.1 ∈ s) (hodd : ∀ k, (l k).Pairwise fun y z => y = z → q y.1 = Parity.even)
    (hl : Function.Injective fun k => (l k : Multiset (ι × ℕ))) : LinearIndependent R fun k => modeWord R x (l k) := by
  classical
  -- the images of the `x i` with `i ∈ s`, and the variables for the other indices
  let f : ι → SymbolAlgebra R q := fun i => if i ∈ s then F (x i) else Voa.gen _ i
  have h1 : ∀ i ∈ s, f i = F (x i) := fun i hi => ite_eq_left hi
  have h2 : ∀ i ∉ s, f i = Voa.gen _ i := fun i hi => ite_eq_right hi
  have hf : HasOPE (commOPE R q) f := hasOPE_commOPE fun i => by
    by_cases hi : i ∈ s
    · rw [h1 i hi, ← F.map_proj, hx i hi]
    · rw [h2 i hi]; exact Voa.gen_homog _ i
  have hinj : Function.Injective hf.lift := injective_of_linear_part fun i => by
    rw [hf.lift_gen]
    by_cases hi : i ∈ s
    · rw [h1 i hi]; exact hF i hi
    · exact ⟨0, by rw [h2 i hi, zero_smul, sub_zero, sub_self]; exact zero_mem _⟩
  -- the homomorphism with `zᵢ ↦ f i` maps the words in the variables to the images of the words in the `x i`
  have h3 : ∀ m : List (ι × ℕ), (∀ y ∈ m, y.1 ∈ s) →
      F (modeWord R x m) = hf.lift (modeWord R (Voa.gen _) m) := fun m hm => by
    induction m with
    | nil => exact F.map_vac.trans hf.lift.map_vac.symm
    | cons y m ih =>
      obtain ⟨hy, hm'⟩ := List.forall_mem_cons.mp hm
      rw [modeWord_cons, modeWord_cons, F.map_prod, hf.lift.map_prod, ih hm', hf.lift_gen, h1 _ hy]
  refine LinearIndependent.of_comp F.toLinearMap ?_
  rw [show (F.toLinearMap ∘ fun k => modeWord R x (l k)) = hf.lift.toLinearMap ∘ fun k => modeWord R (Voa.gen _) (l k)
    from funext fun k => h3 _ (hs k)]
  exact (linearIndependent_modeWord_gen (commOPE_isLie q) hodd hl).map' _ (LinearMap.ker_eq_bot.mpr hinj)

/-- **Free generation from the linear parts of leading terms.** Let `σ` be the leading terms of the vectors of `Voa D`
for a rank `ρ` of the generators. They exist if `D` satisfies skew-symmetry and the Jacobi identity
(`exists_isSymbol`). Let the vectors `uᵢ`, `i ∈ s`, have the parities `q i` and the rank at most `dᵢ`. Suppose that a
homomorphism `F` to the polynomials in supercommuting variables `zᵢ` of the parities `q i` maps the leading term of
every `uᵢ` to the sum of a constant, the variable `zᵢ` and terms of degree at least two. Then words in the `uᵢ` and
their derivatives with different multisets of letters are linearly independent, if every odd letter occurs at most
once. -/
theorem linearIndependent_modeWord_of_symbol_linear_part {D : LinearOPE R G} {ρ : G → ℕ} (hρ : IsRank D ρ)
    {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par} (hσ : IsSymbol D ρ σ) {u : ι → D.Voa} {d : ι → ℕ}
    (hu : ∀ i ∈ s, u i ∈ rankLT D ρ (d i + 1)) (hq : ∀ i ∈ s, proj (𝕜 := R) (q i) (u i) = u i)
    (F : VertexAlgHom R (SymbolAlgebra R D.par) (SymbolAlgebra R q))
    (hF : ∀ i ∈ s, ∃ c : R, F (σ (d i) (u i)) - c • vac (𝕜 := R) - Voa.gen _ i ∈ degGE R q 2)
    (hs : ∀ k, ∀ y ∈ l k, y.1 ∈ s) (hodd : ∀ k, (l k).Pairwise fun y z => y = z → q y.1 = Parity.even)
    (hl : Function.Injective fun k => (l k : Multiset (ι × ℕ))) : LinearIndependent R fun k => modeWord R u (l k) :=
  linearIndependent_modeWord_of_symbol hρ hσ (fun k y hy => hu _ (hs k y hy)) <|
    linearIndependent_modeWord_of_linear_part (fun i hi => by rw [← symbol_proj hσ (hu i hi), hq i hi]) F hF hs hodd hl

end Free

end VertexAlgebraTools

module

public import VertexAlgebraTools.OperatorProducts.ConformalWeights
public import VertexAlgebraTools.LeadingTerms.Products

/-!
# Degrees of words

Let every generator `a` have a degree `g a` in an additive monoid. The space `degSpan D g e` is the span of the words in
creation operators whose letters have the total degree `e`. For example, for a rank `ρ` in place of `g` these are the
combinations of words of the rank `e`.

* `map_mem_rankLT`: a linear map that preserves these spaces for a rank does not raise the rank.
* `letterDer_mem_degSpan`, `letterHom_mem_degSpan`: a derivation of the algebra of symbols that changes the degrees of
  the letters by `j` changes all degrees by `j`, and a linear substitution that preserves the degrees of the letters
  preserves all degrees.
* `mem_span_of_degOp`: let the degrees be integers that are compatible with the operator products. They may depend on
  the modes. If a combination of the words in a set is an eigenvector of the degree operator with the eigenvalue `e`,
  then it is a combination of the words of degree `e` in this set.
* `mem_degSpan_iff`: let the degree of a generator be an integer that is compatible with the operator products. Then the
  vectors of degree `e` are the eigenvectors of the degree operator with the eigenvalue `e`.
* `IsSymbol.mem_degSpan`, `IsSymbol.exists_lift`: the symbols of rank `k` are the combinations of words of rank `k`.
* `IsSymbol.mem_degSpan_prod`, `IsSymbol.exists_lift_prod`: the symbols respect a degree that is compatible with the
  operator products, and every polynomial of given rank and degree is the symbol of a vector of this degree.

*Proof of `mem_span_of_degOp` and of the statements that follow it.* The words are eigenvectors of the degree operator,
and words of different degrees have different eigenvalues. So if an eigenvector is a combination of words of rank `≤ k`,
then it is a combination of those among them that have the right degree.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {R G : Type*} [CommRing R]

section Degree

variable {M : Type*} [AddCommMonoid M]

/-- The span of the words in creation operators whose letters have the total degree `e`. -/
def degSpan (D : LinearOPE R G) (g : G → M) (e : M) : Submodule R D.Voa :=
  Submodule.span R {v | ∃ l : List (G × ℤ), (∀ x ∈ l, x.2 < 0) ∧ (l.map fun x => g x.1).sum = e ∧ v = Voa.word D l}

variable {D : LinearOPE R G} {g : G → M} {e : M}

/-- The vacuum has the degree zero. -/
theorem vac_mem_degSpan : Voa.vac D ∈ degSpan D g 0 := Submodule.subset_span ⟨[], by simp, rfl, rfl⟩

/-- A creation operator `a₍ₘ₎` changes the degree by the degree of `a`. -/
theorem creation_mem_degSpan (a : G) {m : ℤ} (hm : m < 0) {v : D.Voa} (hv : v ∈ degSpan D g e) :
    Voa.op D a m v ∈ degSpan D g (g a + e) := by
  refine (Submodule.span_le (p := (degSpan D g (g a + e)).comap (Voa.op D a m))).mpr ?_ hv
  rintro _ ⟨l, hl, rfl, rfl⟩
  exact Submodule.subset_span ⟨(a, m) :: l, List.forall_mem_cons.mpr ⟨hm, hl⟩, by simp, rfl⟩

/-- A family of subspaces `W e` that contains the vacuum for the degree zero and is stable under the creation operators
contains the vectors of every degree. -/
private theorem degSpan_le {W : M → Submodule R D.Voa} (h0 : Voa.vac D ∈ W 0)
    (h : ∀ a, ∀ m : ℤ, m < 0 → ∀ e, ∀ v ∈ degSpan D g e, v ∈ W e → Voa.op D a m v ∈ W (g a + e)) (e : M) :
    degSpan D g e ≤ W e := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨l, hl, rfl, rfl⟩
  induction l with
  | nil => exact h0
  | cons x l ih =>
    have hl' : ∀ y ∈ l, y.2 < 0 := fun y hy => hl y (by simp [hy])
    rw [List.map_cons, List.sum_cons]
    exact h x.1 x.2 (hl x (by simp)) _ _ (Submodule.subset_span ⟨l, hl', rfl, rfl⟩) (ih hl')

/-- A linear map that maps the combinations of words of rank `j` to combinations of words of rank `j`, for all `j`, does
not raise the rank. -/
theorem map_mem_rankLT {G' : Type*} {D' : LinearOPE R G'} {ρ : G → ℕ} {ρ' : G' → ℕ} {F : D.Voa →ₗ[R] D'.Voa}
    (hF : ∀ j, ∀ v ∈ degSpan D ρ j, F v ∈ degSpan D' ρ' j) {k : ℕ} {v : D.Voa} (hv : v ∈ rankLT D ρ k) :
    F v ∈ rankLT D' ρ' k := by
  refine (Submodule.span_le (p := (rankLT D' ρ' k).comap F)).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  refine Submodule.span_mono ?_ (hF _ _ (Submodule.subset_span ⟨l, hl, rfl, rfl⟩))
  rintro _ ⟨w, hw, e, rfl⟩
  exact ⟨w, hw, e.trans_lt hk, rfl⟩

variable [Algebra ℚ R]

/-- A creation mode of a linear combination of generators of the degree `i` changes the degree by `i`. -/
private theorem linComb_mem_degSpan {l : G →₀ R} {i : M} (hl : ∀ c ∈ l.support, g c = i) {m : ℤ} (hm : m < 0)
    {v : D.Voa} (hv : v ∈ degSpan D g e) :
    prod (𝕜 := R) m (Finsupp.linearCombination R (Voa.gen D) l) v ∈ degSpan D g (i + e) := by
  have h : Finsupp.linearCombination R (Voa.gen D) l ∈
      (degSpan D g (i + e)).comap ((prod (𝕜 := R) (V := D.Voa) m).flip v) := by
    rw [Finsupp.linearCombination_apply]
    refine Submodule.finsuppSum_mem _ _ _ _ fun c hc => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, LinearMap.flip_apply, Voa.prod_gen, ← hl c (Finsupp.mem_support_iff.mpr hc)]
    exact creation_mem_degSpan c hm hv
  exact h

/-- A derivation of the algebra of symbols that changes the degrees of the letters by `j` changes all degrees by `j`. -/
theorem letterDer_mem_degSpan {par : G → Parity} {π : Parity} {A : G → G →₀ R}
    (hA : ∀ a, ∀ c ∈ (A a).support, par c = par a + π) {j : M} (hj : ∀ a, ∀ c ∈ (A a).support, g c = g a + j)
    {x : SymbolAlgebra R par} (hx : x ∈ degSpan (commOPE R par) g e) :
    letterDer par π A x ∈ degSpan (commOPE R par) g (e + j) := by
  refine degSpan_le (W := fun e => (degSpan (commOPE R par) g (e + j)).comap (letterDer par π A)) ?_ ?_ e hx
  · rw [Submodule.mem_comap, (isDerivation_letterDer hA).vac]; exact zero_mem _
  · intro a m hm e v hv hW
    rw [Submodule.mem_comap] at hW ⊢
    rw [letterDer_op hA]
    refine add_mem ?_ (Submodule.smul_mem _ _ ?_)
    · have h := linComb_mem_degSpan (D := commOPE R par) (hj a) hm hv
      rwa [add_right_comm] at h
    · have h := creation_mem_degSpan (D := commOPE R par) (g := g) a hm hW
      rwa [← add_assoc] at h

/-- A linear substitution that preserves the degrees of the letters preserves all degrees. -/
theorem letterHom_mem_degSpan {G' : Type*} {par : G → Parity} {par' : G' → Parity} {g' : G' → M} {A : G → G' →₀ R}
    (hA : ∀ a, ∀ c ∈ (A a).support, par' c = par a) (hj : ∀ a, ∀ c ∈ (A a).support, g' c = g a)
    {x : SymbolAlgebra R par} (hx : x ∈ degSpan (commOPE R par) g e) :
    letterHom A hA x ∈ degSpan (commOPE R par') g' e := by
  refine degSpan_le (W := fun e => (degSpan (commOPE R par') g' e).comap (letterHom A hA).toLinearMap) ?_ ?_ e hx
  · change letterHom A hA (VertexSuperAlgebra.vac (𝕜 := R)) ∈ degSpan (commOPE R par') g' 0
    rw [VertexAlgHom.map_vac]
    exact vac_mem_degSpan
  · intro a m hm e v _ hW
    change letterHom A hA (Voa.op _ a m v) ∈ degSpan (commOPE R par') g' (g a + e)
    rw [letterHom_op]
    exact linComb_mem_degSpan (D := commOPE R par') (hj a) hm hW

end Degree

/-! ### Degrees that are compatible with the operator products -/

/-- **Components of a given degree.** Let the degrees `δ a m` of the operators `a₍ₘ₎` be compatible with the operator
products of `D`. If a vector is a combination of the words in a set `W` and an eigenvector of the degree operator with
the eigenvalue `e`, then it is a combination of the words of degree `e` in this set. -/
theorem mem_span_of_degOp [Algebra ℚ R] {D : LinearOPE R G} {δ : G → ℤ → ℤ}
    (hδ : ModeAlg.IsDegree R D fun a m => ((δ a m : ℤ) : R)) {W : List (G × ℤ) → Prop} {e : ℤ} {v : D.Voa}
    (hv : v ∈ Submodule.span R {v | ∃ l, W l ∧ v = Voa.word D l}) (he : degOp hδ v = ((e : ℤ) : R) • v) :
    v ∈ Submodule.span R {v | ∃ l, W l ∧ wordDeg δ l = e ∧ v = Voa.word D l} := by
  -- the sum of the words of degree `e` and of the other words
  have h1 : v ∈ Submodule.span R {v | ∃ l, W l ∧ wordDeg δ l = e ∧ v = Voa.word D l} ⊔
      Submodule.span R {v | ∃ l, wordDeg δ l ≠ e ∧ v = Voa.word D l} := by
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_ hv
    rintro _ ⟨l, hl, rfl⟩
    by_cases h : wordDeg δ l = e
    · exact Or.inl ⟨l, hl, h, rfl⟩
    · exact Or.inr ⟨l, h, rfl⟩
  obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp h1
  have h2 : degOp hδ x = ((e : ℤ) : R) • x := by
    refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (degOp hδ)
      (((e : ℤ) : R) • LinearMap.id))).mpr ?_ hx)
    rintro _ ⟨l, -, rfl, rfl⟩
    exact degOp_word hδ l
  have h3 : degOp hδ y = ((e : ℤ) : R) • y := by
    rw [map_add, h2, smul_add] at he
    exact add_left_cancel he
  have h4 : y = 0 := eq_zero_of_eigen (fun z hz => by
    obtain ⟨l, hl, rfl⟩ := hz
    refine ⟨_, ?_, degOp_word hδ l⟩
    rw [← Int.cast_sub]
    exact isUnit_intCast _ (sub_ne_zero.mpr (Ne.symm hl))) hy h3
  rwa [h4, add_zero]

section Integer

variable {D : LinearOPE R G} {g : G → ℤ} (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R))
include hg

/-- The vectors of degree `e` are the eigenvectors of the degree operator with the eigenvalue `e`. -/
theorem mem_degSpan_iff [Algebra ℚ R] {e : ℤ} {v : D.Voa} :
    v ∈ degSpan D g e ↔ degOp (δ := fun a _ => g a) hg v = ((e : ℤ) : R) • v := by
  refine ⟨fun hv => ?_, fun he => ?_⟩
  · refine LinearMap.mem_eqLocus.mp ((Submodule.span_le (p := LinearMap.eqLocus (degOp (δ := fun a _ => g a) hg)
      (((e : ℤ) : R) • LinearMap.id))).mpr ?_ hv)
    rintro _ ⟨l, -, rfl, rfl⟩
    exact degOp_word (δ := fun a _ => g a) hg l
  · have h := mem_span_of_degOp (δ := fun a _ => g a) hg (W := fun l => ∀ x ∈ l, x.2 < 0) (v := v)
      ((Voa.span_word D).ge Submodule.mem_top) he
    exact h

end Integer

/-! ### Degrees of symbols -/

namespace IsSymbol

variable [Algebra ℚ R] {D : LinearOPE R G} {ρ : G → ℕ} {σ : ℕ → D.Voa →ₗ[R] SymbolAlgebra R D.par}

/-- The rank of a word is the first component of its degree with respect to `(ρ, g)`. -/
private theorem sum_prod {M : Type*} [AddCommMonoid M] (g : G → M) (l : List (G × ℤ)) :
    (l.map fun x => (ρ x.1, g x.1)).sum = (wordRank ρ l, (l.map fun x => g x.1).sum) := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.map_cons, List.sum_cons, ih, wordRank_cons, List.map_cons, List.sum_cons]; rfl

/-- The symbols of rank `k` are combinations of words of rank `k`. -/
theorem mem_degSpan (hσ : IsSymbol D ρ σ) {k : ℕ} {v : D.Voa}
    (hv : v ∈ rankLT D ρ (k + 1)) : σ k v ∈ degSpan (commOPE R D.par) ρ k := by
  refine (Submodule.span_le (p := (degSpan (commOPE R D.par) ρ k).comap (σ k))).mpr ?_ hv
  rintro _ ⟨l, hl, hk, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
  · rw [hσ.low k _ (word_mem_rankLT hl h)]; exact zero_mem _
  · rw [hσ.word l hl]
    exact Submodule.subset_span ⟨l, hl, rfl, rfl⟩

/-- The symbols respect a degree that is compatible with the operator products. -/
theorem mem_degSpan_prod (hσ : IsSymbol D ρ σ) {g : G → ℤ}
    (hg : ModeAlg.IsDegree R D fun a _ => ((g a : ℤ) : R)) {k : ℕ} {e : ℤ} {v : D.Voa} (hv : v ∈ rankLT D ρ (k + 1))
    (he : v ∈ degSpan D g e) : σ k v ∈ degSpan (commOPE R D.par) (fun a => (ρ a, g a)) (k, e) := by
  have h1 := mem_span_of_degOp (δ := fun a _ => g a) hg (W := fun l => (∀ x ∈ l, x.2 < 0) ∧ wordRank ρ l < k + 1)
    (e := e) (v := v) (Submodule.span_mono (by rintro _ ⟨l, hl, hk, rfl⟩; exact ⟨l, ⟨hl, hk⟩, rfl⟩) hv)
      ((mem_degSpan_iff hg).mp he)
  refine (Submodule.span_le (p := (degSpan (commOPE R D.par) (fun a => (ρ a, g a)) (k, e)).comap (σ k))).mpr ?_ h1
  rintro _ ⟨l, ⟨hl, hk⟩, rfl, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  rcases (Nat.lt_succ_iff.mp hk).lt_or_eq with h | rfl
  · rw [hσ.low k _ (word_mem_rankLT hl h)]; exact zero_mem _
  · rw [hσ.word l hl]
    exact Submodule.subset_span ⟨l, hl, sum_prod g l, rfl⟩

/-- **Lifts of symbols.** Every combination of words of rank `k` in the algebra of symbols is the symbol of a vector of
rank `≤ k`. -/
theorem exists_lift (hσ : IsSymbol D ρ σ) {k : ℕ} {s : SymbolAlgebra R D.par}
    (hs : s ∈ degSpan (commOPE R D.par) ρ k) : ∃ v ∈ rankLT D ρ (k + 1), σ k v = s := by
  refine (Submodule.span_le (p := (rankLT D ρ (k + 1)).map (σ k))).mpr ?_ hs
  rintro _ ⟨l, hl, rfl, rfl⟩
  exact ⟨Voa.word D l, word_mem_rankLT hl (Nat.lt_succ_self _), hσ.word l hl⟩

/-- **Lifts of symbols with a degree.** Every combination of words of rank `k` and of degree `e` in the algebra of
symbols is the symbol of a vector of rank `≤ k` and of degree `e`. The degree is given by an arbitrary function `g`. -/
theorem exists_lift_prod (hσ : IsSymbol D ρ σ) {M : Type*} [AddCommMonoid M] {g : G → M} {k : ℕ}
    {e : M} {s : SymbolAlgebra R D.par} (hs : s ∈ degSpan (commOPE R D.par) (fun a => (ρ a, g a)) (k, e)) :
    ∃ v ∈ rankLT D ρ (k + 1), v ∈ degSpan D g e ∧ σ k v = s := by
  suffices h : s ∈ (rankLT D ρ (k + 1) ⊓ degSpan D g e).map (σ k) by
    obtain ⟨v, hv, e⟩ := h
    exact ⟨v, hv.1, hv.2, e⟩
  refine Submodule.span_le.mpr ?_ hs
  rintro _ ⟨l, hl, he, rfl⟩
  rw [sum_prod, Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  exact ⟨Voa.word D l, ⟨word_mem_rankLT hl (Nat.lt_succ_self _), Submodule.subset_span ⟨l, hl, rfl, rfl⟩⟩, hσ.word l hl⟩

end IsSymbol

end LinearOPE

end VertexAlgebraTools

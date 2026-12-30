module

public import VertexAlgebraTools.LeadingTerms.Degrees
public import VertexAlgebraTools.LeadingTerms.Homotopies

import Mathlib.Tactic.Abel

/-!
# Complexes with a linear leading part

Let `D` and `D₁` be lists of linear operator products that satisfy skew-symmetry and the Jacobi identity, and let `ρ` be
a rank for `D`. Let `Q` be an odd derivation of `Voa D` with `Q² = 0`. Suppose that `Qa = d(a)` up to vectors of rank
smaller than `ρ(a)`, where `d` is a linear map of the letters with a homotopy `k` (`LetterHomotopy`). So `n = dk + kd`
is one on some letters and zero on the others, up to a linear change of the letters. This file contains three theorems.

* `hom_injective_of_symbol`: a homomorphism `f : Voa D₁ → Voa D` that maps the generators to different generators, up
  to lower rank, is injective, and it preserves the ranks.
* `exists_eq_add_of_apply_mem_range`: suppose that the generators of `Voa D₁` correspond to the letters with `n = 0`,
  and that `Q` preserves the image of `f`. Then the letters with `n = 1` can be eliminated: if `Qx` belongs to the
  image of `f`, then `x` is the sum of an element of the image of `f` and of an exact vector.
* `exists_apply_eq_of_closed`: let the generators have degrees `g(a)` that are raised by `Q` by one, such that `n = 1`
  on all letters of a degree different from zero. Then the closed vectors of a degree different from zero are exact.
  Moreover such a vector is equal to `Qu`, where the rank of `u` is not larger than the rank of the vector
  (`exists_apply_eq_of_closed_rankLT`).

*Proofs.* All proofs are inductions on the rank. For the second theorem let `x` be a vector of rank `k` with the
symbol `s`. The symbol of `Qx` is `diff s`, and it is a polynomial in the letters with `n = 0`. So `s = pr s + diff t`
with a polynomial `t` (`LetterHomotopy.exists_eq_pr_add`). The polynomial `pr s` is the symbol of a vector `f u`, and
`t` is the symbol of a vector `y`. Then `x - f u - Q y` has a smaller rank, and one can apply the induction hypothesis
to this vector. The proof of the third theorem is the same, with `pr s = 0`.

*Sources.* Related theorems are Lemma 3.4 of Kac and Wakimoto, arXiv:math-ph/0304011, for linear differentials, and
Lemma 4.18 and Theorem 4.19 of De Sole and Kac, arXiv:math-ph/0511055, for almost linear ones. The hypotheses here are
different.
-/

@[expose] public section

noncomputable section

namespace VertexAlgebraTools

open VertexSuperAlgebra

namespace LinearOPE

variable {K : Type*} [Field K] {G G₁ : Type*} {D : LinearOPE K G} {D₁ : LinearOPE K G₁} {ρ : G → ℕ}

/-! ### Injective maps of the generators -/

section Injective

variable {j : G₁ → G}

/-- The substitution of the letters `a ↦ j(a)`. -/
private def incl (j : G₁ → G) (a : G₁) : G →₀ K := Finsupp.single (j a) 1

private theorem of_mem_incl {a : G₁} {c : G} (hc : c ∈ (incl (K := K) j a).support) : c = j a :=
  Finset.mem_singleton.mp (Finsupp.support_single_subset hc)

open Classical in
/-- The substitution of the letters that maps `j(a)` to `a` and the other letters to zero. -/
private def retr (j : G₁ → G) (b : G) : G₁ →₀ K := if h : ∃ a, j a = b then Finsupp.single h.choose 1 else 0

private theorem of_mem_retr {b : G} {c : G₁} (hc : c ∈ (retr (K := K) j b).support) : j c = b := by
  unfold retr at hc
  split_ifs at hc with h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hc)]
    exact h.choose_spec
  · simp at hc

private theorem retr_apply (hj : Function.Injective j) (a : G₁) : retr (K := K) j (j a) = Finsupp.single a 1 := by
  have h : ∃ a', j a' = j a := ⟨a, rfl⟩
  rw [retr, dite_eq_left h, hj h.choose_spec]

private theorem retr_eq_zero {b : G} (hb : b ∉ Set.range j) : retr (K := K) j b = 0 := dite_eq_right hb

private theorem incl_par (hpar : ∀ a, D.par (j a) = D₁.par a) (a : G₁) :
    ∀ c ∈ (incl (K := K) j a).support, D.par c = D₁.par a := fun c hc => by rw [of_mem_incl hc, hpar]

private theorem retr_par (hpar : ∀ a, D.par (j a) = D₁.par a) (b : G) :
    ∀ c ∈ (retr (K := K) j b).support, D₁.par c = D.par b := fun c hc => by rw [← hpar, of_mem_retr hc]

variable [Algebra ℚ K] (hpar : ∀ a, D.par (j a) = D₁.par a)

/-- The substitution `a ↦ j(a)` is injective. -/
private theorem incl_injective (hj : Function.Injective j) :
    Function.Injective (letterHom (R := K) (incl j) (incl_par hpar)) := by
  have h : (letterHom (R := K) (retr j) (retr_par hpar)).comp (letterHom (incl j) (incl_par hpar)) =
      VertexAlgHom.id _ := Voa.hom_ext fun a => by
    change letterHom (retr j) (retr_par hpar) (letterHom (incl j) (incl_par hpar) _) = Voa.gen _ a
    rw [letterHom_gen, letterHom_linComb, incl, Finsupp.linearCombination_single, one_smul, retr_apply hj,
      Finsupp.linearCombination_single, one_smul]
  exact Function.LeftInverse.injective (g := letterHom (retr j) (retr_par hpar)) fun x => DFunLike.congr_fun h x

/-- The symbols of the images under `f`. -/
private theorem symbol_apply {f : VertexAlgHom K D₁.Voa D.Voa}
    (hf : ∀ a, f (Voa.gen D₁ a) - Voa.gen D (j a) ∈ rankLT D ρ (ρ (j a)))
    {σ : ℕ → D.Voa →ₗ[K] SymbolAlgebra K D.par} (hσ : IsSymbol D ρ σ)
    {σ₁ : ℕ → D₁.Voa →ₗ[K] SymbolAlgebra K D₁.par} (hσ₁ : IsSymbol D₁ (fun a => ρ (j a)) σ₁) (hρ : IsRank D ρ)
    {k : ℕ} {v : D₁.Voa} (hv : v ∈ rankLT D₁ (fun a => ρ (j a)) (k + 1)) :
    f v ∈ rankLT D ρ (k + 1) ∧ σ k (f v) = letterHom (incl j) (incl_par hpar) (σ₁ k v) :=
  IsSymbol.apply_hom hσ₁ hσ hρ (incl_par hpar) (fun a c hc => by rw [of_mem_incl hc]) (fun a => by
    rw [incl, Finsupp.linearCombination_single, one_smul]; exact hf a) hv

omit hpar

/-- **Homomorphisms that are injective up to lower rank are injective.** Let `D` and `D₁` satisfy the Jacobi identity.
Let `f : Voa D₁ → Voa D` be a homomorphism such that `f(a) = j(a)` up to vectors of rank smaller than `ρ(j(a))`, for an
injective map `j` of the generators that preserves the parity. Then `f` is injective, and it preserves the ranks. -/
theorem hom_injective_of_symbol (h : IsLie D) (h₁ : IsLie D₁) (hρ : IsRank D ρ) (hj : Function.Injective j)
    (hρ₁ : IsRank D₁ fun a => ρ (j a)) (hpar : ∀ a, D.par (j a) = D₁.par a) {f : VertexAlgHom K D₁.Voa D.Voa}
    (hf : ∀ a, f (Voa.gen D₁ a) - Voa.gen D (j a) ∈ rankLT D ρ (ρ (j a))) :
    Function.Injective f ∧ ∀ k v, f v ∈ rankLT D ρ k ↔ v ∈ rankLT D₁ (fun a => ρ (j a)) k := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol h hρ
  obtain ⟨σ₁, hσ₁⟩ := exists_isSymbol h₁ hρ₁
  -- a vector whose image has a lower rank has a lower rank
  have h1 : ∀ k v, f v ∈ rankLT D ρ k → ∀ i, v ∈ rankLT D₁ (fun a => ρ (j a)) (k + i) →
      v ∈ rankLT D₁ (fun a => ρ (j a)) k := by
    intro k v hv i
    induction i with
    | zero => exact id
    | succ i ih =>
      intro hvi
      refine ih (hσ₁.ker (k + i) v hvi (incl_injective hpar hj ?_))
      rw [← (symbol_apply hpar hf hσ hσ₁ hρ (k := k + i) hvi).2, map_zero]
      exact hσ.low _ _ (rankLT_mono (Nat.le_add_right k i) hv)
  have h2 : ∀ k v, f v ∈ rankLT D ρ k → v ∈ rankLT D₁ (fun a => ρ (j a)) k := fun k v hv => by
    obtain ⟨i, hi⟩ := exists_mem_rankLT (ρ := fun a => ρ (j a)) v
    exact h1 k v hv i (rankLT_mono (Nat.le_add_left i k) hi)
  refine ⟨(injective_iff_map_eq_zero f).mpr fun v hv => ?_, fun k v => ⟨h2 k v, fun hv => ?_⟩⟩
  · have h3 := h2 0 v (by rw [hv]; exact zero_mem _)
    rwa [rankLT_zero, Submodule.mem_bot] at h3
  · rcases k with _ | k
    · rw [rankLT_zero, Submodule.mem_bot] at hv
      rw [hv, map_zero]; exact zero_mem _
    · exact (symbol_apply hpar hf hσ hσ₁ hρ hv).1

/-- **Elimination of generators.** Let `D` and `D₁` satisfy the Jacobi identity. Let `Q` be an odd derivation of `Voa D`
with `Q² = 0`, and let `H` be a differential on the letters with a homotopy such that `Qa = d(a)` up to vectors of rank
smaller than `ρ(a)`. Let `f : Voa D₁ → Voa D` be a homomorphism with `f(a) = j(a)` up to vectors of rank smaller than
`ρ(j(a))`, for an injective map `j` of the generators that preserves the parity. Suppose that `n = 0` on the generators
`j(a)`, that `n = 1` on the other generators of `D`, and that `Q` maps the image of `f` to itself. If `Qx` belongs to
the image of `f`, then `x` is the sum of an element of the image of `f` and of an exact vector. -/
theorem exists_eq_add_of_apply_mem_range (h : IsLie D) (h₁ : IsLie D₁) (hρ : IsRank D ρ) (hj : Function.Injective j)
    (hρ₁ : IsRank D₁ fun a => ρ (j a)) (hpar : ∀ a, D.par (j a) = D₁.par a) {f : VertexAlgHom K D₁.Voa D.Voa}
    (hf : ∀ a, f (Voa.gen D₁ a) - Voa.gen D (j a) ∈ rankLT D ρ (ρ (j a))) {Q : Module.End K D.Voa}
    (hQ : IsDerivation D Parity.odd Q) (hQQ : ∀ v, Q (Q v) = 0) (H : LetterHomotopy K D.par ρ)
    (hQH : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination K (Voa.gen D) (H.d a) ∈ rankLT D ρ (ρ a))
    (h0 : ∀ a, H.n (j a) = 0) (h1 : ∀ b, b ∉ Set.range j → H.n b = Finsupp.single b 1)
    (hQf : ∀ v, ∃ w, Q (f v) = f w) {x : D.Voa} (hx : ∃ w, Q x = f w) : ∃ u y, x = f u + Q y := by
  obtain ⟨-, hrank⟩ := hom_injective_of_symbol h h₁ hρ hj hρ₁ hpar hf
  obtain ⟨σ, hσ⟩ := exists_isSymbol h hρ
  -- the symbol of `Qv` is the image of the symbol of `v` under the differential of the algebra of symbols
  have hQσ : ∀ k, ∀ v ∈ rankLT D ρ (k + 1), Q v ∈ rankLT D ρ (k + 1) ∧ σ k (Q v) = H.diff (σ k v) :=
    fun _ _ hv => hσ.apply_derivation hρ hQ H.d_mem hQH hv
  obtain ⟨σ₁, hσ₁⟩ := exists_isSymbol h₁ hρ₁
  -- the letters with `n = 0` are the letters `j(a)`
  have hpr : (letterHom (R := K) (incl j) (incl_par hpar)).comp (letterHom (retr j) (retr_par hpar)) = H.pr :=
    Voa.hom_ext fun b => by
      change letterHom (incl j) (incl_par hpar) (letterHom (retr j) (retr_par hpar) _) = _
      rw [H.pr_gen, letterHom_gen, letterHom_linComb]
      by_cases hb : b ∈ Set.range j
      · obtain ⟨a, rfl⟩ := hb
        rw [retr_apply hj, Finsupp.linearCombination_single, one_smul, h0, sub_zero]; rfl
      · rw [retr_eq_zero hb, h1 b hb, sub_self, map_zero]
  have hpr' : ∀ s, H.pr (letterHom (incl j) (incl_par hpar) s) = letterHom (incl j) (incl_par hpar) s := by
    have e : H.pr.comp (letterHom (R := K) (incl j) (incl_par hpar)) = letterHom (incl j) (incl_par hpar) :=
      Voa.hom_ext fun a => by
        change H.pr (letterHom (incl j) (incl_par hpar) _) = _
        rw [letterHom_gen, incl, Finsupp.linearCombination_single, one_smul, H.pr_gen, h0, sub_zero,
          Finsupp.linearCombination_single, one_smul]
    exact fun s => DFunLike.congr_fun e s
  -- induction on the rank
  have key : ∀ k, ∀ x ∈ rankLT D ρ k, (∃ w, Q x = f w) → ∃ u y, x = f u + Q y := by
    intro k
    induction k with
    | zero =>
      intro x hx _
      rw [rankLT_zero, Submodule.mem_bot] at hx
      exact ⟨0, 0, by rw [hx, map_zero, map_zero, add_zero]⟩
    | succ k ih =>
      rintro x hx ⟨w, hw⟩
      have hs := hσ.mem_degSpan hx
      -- the symbol of `Qx` is a polynomial in the letters `j(a)`
      have hw1 : w ∈ rankLT D₁ (fun a => ρ (j a)) (k + 1) :=
        (hrank _ w).mp (hw ▸ (hQσ k x hx).1)
      have e1 : H.diff (σ k x) = letterHom (incl j) (incl_par hpar) (σ₁ k w) := by
        rw [← (symbol_apply hpar hf hσ hσ₁ hρ hw1).2, ← hw, (hQσ k x hx).2]
      have e2 : H.count (H.diff (σ k x)) = 0 := by rw [H.count_eq_zero_iff, e1, hpr']
      have hcount : ∀ y ∈ degSpan (commOPE K D.par) ρ k, H.count y ∈ degSpan (commOPE K D.par) ρ k := fun y hy =>
        letterDer_mem_degSpan (j := 0) (fun a c hc => by rw [(H.n_mem a c hc).1]; cases D.par a <;> rfl)
          (fun a c hc => (H.n_mem a c hc).2) hy
      obtain ⟨u, hu, e3⟩ := H.exists_eq_pr_add hcount hs e2
      -- lifts of the two terms
      have ht : H.htpy u ∈ degSpan (commOPE K D.par) ρ k :=
        letterDer_mem_degSpan (j := 0) (fun a c hc => (H.k_mem a c hc).1) (fun a c hc => (H.k_mem a c hc).2) hu
      obtain ⟨y, hy, ey⟩ := hσ.exists_lift ht
      have hp : letterHom (retr j) (retr_par hpar) (σ k x) ∈ degSpan (commOPE K D₁.par) (fun a => ρ (j a)) k :=
        letterHom_mem_degSpan (retr_par hpar) (fun b c hc => by rw [of_mem_retr hc]) hs
      obtain ⟨z, hz, ez⟩ := hσ₁.exists_lift hp
      have hfz := symbol_apply hpar hf hσ hσ₁ hρ hz
      have e4 : σ k (f z) = H.pr (σ k x) := by
        rw [hfz.2, ez, ← hpr]; rfl
      obtain ⟨w', hw'⟩ := hQf z
      obtain ⟨u', y', e6⟩ := ih (x - f z - Q y)
        (hσ.ker k _ (sub_mem (sub_mem hx hfz.1) (hQσ k y hy).1) (by
          rw [map_sub, map_sub, e4, (hQσ k y hy).2, ey, sub_sub, ← e3, sub_self]))
        ⟨w - w', by rw [map_sub, map_sub, hQQ, sub_zero, hw, hw', map_sub]⟩
      refine ⟨z + u', y + y', ?_⟩
      rw [map_add, map_add, show x = x - f z - Q y + (f z + Q y) by abel, e6]
      abel
  obtain ⟨k, hk⟩ := exists_mem_rankLT (ρ := ρ) x
  exact key k x hk hx

end Injective

/-! ### Vanishing of the cohomology -/

section Vanishing

variable [Algebra ℚ K]

/-- **Closed vectors of a degree different from zero are exact, with ranks.** Let `D` satisfy the Jacobi identity. Let
`Q` be an odd derivation of `Voa D` with `Q² = 0`, and let `H` be a differential on the letters with a homotopy such
that `Qa = d(a)` up to vectors of rank smaller than `ρ(a)`. Let the generators have integral degrees `g(a)` that are
compatible with the operator products, and suppose that `Q` raises the degree by one and that the homotopy lowers it by
one. If `n = 1` on all generators with `g(a) ≠ 0`, then every closed vector of a degree `e ≠ 0` is the image of a vector
`u` of the degree `e - 1` under `Q`. If the closed vector has a rank smaller than `k`, then so does `u`. -/
theorem exists_apply_eq_of_closed_rankLT (h : IsLie D) (hρ : IsRank D ρ) {Q : Module.End K D.Voa}
    (hQ : IsDerivation D Parity.odd Q) (hQQ : ∀ v, Q (Q v) = 0) (H : LetterHomotopy K D.par ρ)
    (hQH : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination K (Voa.gen D) (H.d a) ∈ rankLT D ρ (ρ a)) {g : G → ℤ}
    (hg : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)) (hQg : ∀ e, ∀ v ∈ degSpan D g e, Q v ∈ degSpan D g (e + 1))
    (hdg : ∀ a, ∀ c ∈ (H.d a).support, g c = g a + 1) (hkg : ∀ a, ∀ c ∈ (H.k a).support, g c = g a - 1)
    (hn : ∀ a, g a ≠ 0 → H.n a = Finsupp.single a 1) {e : ℤ} (he : e ≠ 0) (k : ℕ) {v : D.Voa} (hk : v ∈ rankLT D ρ k)
    (hv : v ∈ degSpan D g e) (h0 : Q v = 0) : ∃ u ∈ rankLT D ρ k, u ∈ degSpan D g (e - 1) ∧ Q u = v := by
  obtain ⟨σ, hσ⟩ := exists_isSymbol h hρ
  -- the symbol of `Qv` is the image of the symbol of `v` under the differential of the algebra of symbols
  have hQσ : ∀ k, ∀ v ∈ rankLT D ρ (k + 1), Q v ∈ rankLT D ρ (k + 1) ∧ σ k (Q v) = H.diff (σ k v) :=
    fun _ _ hv => hσ.apply_derivation hρ hQ H.d_mem hQH hv
  -- the anticommutator preserves the degree
  have hng : ∀ a, ∀ c ∈ (H.n a).support, g c = g a := fun a c hc => by
    classical
    rcases Finset.mem_union.mp (Finsupp.support_add hc) with h1 | h1
    · obtain ⟨b, hb, hc⟩ := exists_of_mem_support_linComb h1
      rw [hdg b c hc, hkg a b hb, sub_add_cancel]
    · obtain ⟨b, hb, hc⟩ := exists_of_mem_support_linComb h1
      rw [hkg b c hc, hdg a b hb, add_sub_cancel_right]
  -- the homomorphism `pr` vanishes on the polynomials of a degree different from zero
  have hpr : ∀ (k : ℕ) (s : SymbolAlgebra K D.par), s ∈ degSpan (commOPE K D.par) (fun a => (ρ a, g a)) (k, e) →
      H.pr s = 0 := fun k s hs => by
    refine (Submodule.span_le (p := LinearMap.ker H.pr.toLinearMap)).mpr ?_ hs
    rintro _ ⟨l, -, hl, rfl⟩
    change H.pr (Voa.word _ l) = 0
    have hl' : (l.map fun x => g x.1).sum ≠ 0 := by
      have e1 : ((l.map fun x => (ρ x.1, g x.1)).sum).2 = (l.map fun x => g x.1).sum := by
        clear hl
        induction l with
        | nil => rfl
        | cons x l ih => rw [List.map_cons, List.sum_cons, Prod.snd_add, ih, List.map_cons, List.sum_cons]
      rw [← e1, hl]; exact he
    clear hl
    induction l with
    | nil => exact absurd rfl hl'
    | cons x l ih =>
      rw [Voa.word_cons, ← Voa.prod_gen, VertexAlgHom.map_prod]
      by_cases hx : g x.1 = 0
      · rw [ih (by rwa [List.map_cons, List.sum_cons, hx, zero_add] at hl'), map_zero]
      · rw [H.pr_gen, hn _ hx, sub_self, map_zero, map_zero, LinearMap.zero_apply]
  -- induction on the rank
  induction k generalizing v with
  | zero =>
    rw [rankLT_zero, Submodule.mem_bot] at hk
    exact ⟨0, zero_mem _, zero_mem _, by rw [hk, map_zero]⟩
  | succ k ih =>
    have hs := hσ.mem_degSpan_prod hg hk hv
    have e1 : H.diff (σ k v) = 0 := by rw [← (hQσ k v hk).2, h0, map_zero]
    have hcount : ∀ y ∈ degSpan (commOPE K D.par) (fun a => (ρ a, g a)) (k, e),
        H.count y ∈ degSpan (commOPE K D.par) (fun a => (ρ a, g a)) (k, e) := fun y hy => by
      have h1 := letterDer_mem_degSpan (par := D.par) (g := fun a => (ρ a, g a)) (j := 0) (π := Parity.even)
        (A := H.n) (fun a c hc => by rw [(H.n_mem a c hc).1]; cases D.par a <;> rfl)
        (fun a c hc => by rw [add_zero, (H.n_mem a c hc).2, hng a c hc]) hy
      rwa [add_zero] at h1
    obtain ⟨u, hu, e2⟩ := H.exists_eq_pr_add hcount hs (by rw [e1, map_zero])
    rw [hpr k _ hs, zero_add] at e2
    -- a lift of the homotopy
    have ht : H.htpy u ∈ degSpan (commOPE K D.par) (fun a => (ρ a, g a)) (k, e - 1) := by
      have h1 := letterDer_mem_degSpan (par := D.par) (g := fun a => (ρ a, g a)) (j := (0, -1)) (π := Parity.odd)
        (A := H.k) (fun a c hc => (H.k_mem a c hc).1)
        (fun a c hc => by rw [(H.k_mem a c hc).2, hkg a c hc, Prod.mk_add_mk, add_zero, sub_eq_add_neg]) hu
      rwa [Prod.mk_add_mk, add_zero, ← sub_eq_add_neg] at h1
    obtain ⟨y, hy, hye, ey⟩ := hσ.exists_lift_prod ht
    have hQy : Q y ∈ degSpan D g e := by
      have h1 := hQg _ y hye
      rwa [sub_add_cancel] at h1
    obtain ⟨w, hwr, hw, e4⟩ := ih
      (hσ.ker k _ (sub_mem hk (hQσ k y hy).1) (by
        rw [map_sub, (hQσ k y hy).2, ey, ← e2, sub_self]))
      (sub_mem hv hQy) (by rw [map_sub, h0, hQQ, sub_zero])
    exact ⟨w + y, add_mem (rankLT_mono (Nat.le_succ k) hwr) hy, add_mem hw hye, by rw [map_add, e4, sub_add_cancel]⟩

/-- **Closed vectors of a degree different from zero are exact.** Let `D` satisfy the Jacobi identity. Let `Q` be an odd
derivation of `Voa D` with `Q² = 0`, and let `H` be a differential on the letters with a homotopy such that `Qa = d(a)`
up to vectors of rank smaller than `ρ(a)`. Let the generators have integral degrees `g(a)` that are compatible with the
operator products, and suppose that `Q` raises the degree by one and that the homotopy lowers it by one. If `n = 1` on
all generators of a degree different from zero, then every closed vector of a degree `e ≠ 0` is the image of a vector of
the degree `e - 1` under `Q`. -/
theorem exists_apply_eq_of_closed (h : IsLie D) (hρ : IsRank D ρ) {Q : Module.End K D.Voa}
    (hQ : IsDerivation D Parity.odd Q) (hQQ : ∀ v, Q (Q v) = 0) (H : LetterHomotopy K D.par ρ)
    (hQH : ∀ a, Q (Voa.gen D a) - Finsupp.linearCombination K (Voa.gen D) (H.d a) ∈ rankLT D ρ (ρ a)) {g : G → ℤ}
    (hg : ModeAlg.IsDegree K D fun a _ => ((g a : ℤ) : K)) (hQg : ∀ e, ∀ v ∈ degSpan D g e, Q v ∈ degSpan D g (e + 1))
    (hdg : ∀ a, ∀ c ∈ (H.d a).support, g c = g a + 1) (hkg : ∀ a, ∀ c ∈ (H.k a).support, g c = g a - 1)
    (hn : ∀ a, g a ≠ 0 → H.n a = Finsupp.single a 1) {e : ℤ} (he : e ≠ 0) {v : D.Voa} (hv : v ∈ degSpan D g e)
    (h0 : Q v = 0) : ∃ u ∈ degSpan D g (e - 1), Q u = v := by
  obtain ⟨k, hk⟩ := exists_mem_rankLT (ρ := ρ) v
  obtain ⟨u, -, hu, h1⟩ := exists_apply_eq_of_closed_rankLT h hρ hQ hQQ H hQH hg hQg hdg hkg hn he k hk hv h0
  exact ⟨u, hu, h1⟩

end Vanishing

end LinearOPE

end VertexAlgebraTools

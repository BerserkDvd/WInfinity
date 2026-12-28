module

public import W1Infinity.BRST.SpectralFlow.Twist.IndexLists
public import W1Infinity.BRST.Twisting.Towers
public import W1Infinity.BRST.SpectralFlow.Reduction.FlowLineCohomology

/-!
# The twist data of the reduction with a flow

Let `p` be the parities of the indices `I` of `𝔤𝔩(M|L)`, in the first column `q = 0` of the Drinfeld–Sokolov reduction
from `𝔤𝔩(M+n|L)`, together with the block row `r₀`. The hatted currents `Ê_{u,r₀}`, `u ∈ I`, are closed for the BRST
operator, so they define elements of the reduction `HookReduction p q Ψ` (`reductionRoot`). For a flow `g` with the
value `α = g_0` the twist inverts the unflowed modes `e_{u,m} = Ê_{u,r₀}(-m)` for the even `u ∈ I` and `1 ≤ m ≤ α`;
in the module with the flow these are the modes with the index `α - m` (`twistData`).

* `rootCurr_mem`: **`Q Ê_{u,r₀} = 0`** for every `u ∈ I`, even or odd.
* `proj_reductionRoot`, `isAdNilpotent_reductionRoot`: the classes `Ê_{u,r₀}` for even `u` are even and
  ad-nilpotent, so they are twist data.
* `rootWeight`, `isAdNilpotent_gen`: the grading of the generators `Ê_rs` by `1 + col r - col s - ([r ∈ I] - [s ∈ I])`,
  the weight minus the charge, for which `Ê_{u,r_q}` has the weight zero; **a generator of weight zero is
  ad-nilpotent**. Ad-nilpotence passes to vertex subalgebras and to images (`isAdNilpotent_subalgebra`,
  `isAdNilpotent_map`).
* `prod_reductionRoot`: the nonnegative products of two classes `Ê_{u,r₀}`, `Ê_{v,r₀}` vanish; so for even `u` their
  modes commute on every module (`commute_act_reductionRoot`).
* `reductionCharge`: the charge vector `J = ∑_{a ∈ I} E_aa`. On every module `[J₍₀₎, a₍ₖ₎] = c a₍ₖ₎` if `J₍₀₎a = c a`
  (`act_reductionCharge`); the currents of `𝔤𝔩(M|L)` have the charge `0` (`prod_reductionCharge_curr`) and the
  classes `Ê_{u,r₀}` the charge `1` (`prod_reductionCharge_root`).
* `twistData`: the list of the twist data `(Ê_{u,r₀}, α - m)`.

*Proofs.* `rootCurr_mem`: term by term in the hatted BRST operator, as for `Q_hat_inr`: the ghost `c` of the pair
`(t, u)` vanishes because the degree `-col t` of the pair is not positive, the products with `Ê_{u,r₀}` of the other
terms need a column `> 0` and `≤ 0` at the same time, and the character vanishes on `(u, t)`. The parity of `u` is not
used. Ad-nilpotence: every generator `Ê_rs` of the affine algebra of the parabolic subalgebra has a Drinfeld–Sokolov
weight `1 + col r - col s ≥ 1` and a charge `[r ∈ I] - [s ∈ I]` between `-1` and `1`, and both are additive in the
operator products; so the weight minus the charge is a grading by natural numbers (`rootWeight`), and `Ê_{u,r₀}` has
the grade zero. A product `u₍ⱼ₎a`, `j ≥ 0`, of a generator of grade zero lowers the grade by `j + 1`, so `N`
products vanish on a vector of grade less than `N`, and every vector is a finite sum of homogeneous ones. The classes
inherit ad-nilpotence through the closed vectors and the surjective homomorphism `hookClass`. The products of two
roots: `[E_{u r₀}, E_{v r₀}] = 0` and the invariant form vanishes on the pair; so the commutator formula has no terms.
The charges: `hookClass` is a homomorphism, and `∑_b diagWt b (u, r₀) = 1`.
-/

@[expose] public section

noncomputable section

namespace W1Infinity.BRST.Hook

open W1Infinity.VOA W1Infinity.Algebra VertexSuperAlgebra LinearOPE
open Cohomology (VertexSuperModule)
open Twisting (TwistDatum IsAdNilpotent)

variable {K : Type*} [Field K] [Algebra ℚ K] {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ} (p : I → Parity)
  (q : Fin n) (Ψ : K)

/-! ### The roots -/

/-- **The hatted current `Ê_{u,r_q}`** from the block row in the column `q` to the index `u ∈ I`. -/
def rootCurr (u : I) : NegAlgebra p q Ψ := neg p q Ψ (.inr u) (.inl q)

/-- **`Q Ê_{u,r₀} = 0`**: the hatted current `Ê_{u,r₀}` is closed, for every index `u ∈ I` of the first column. -/
theorem rootCurr_mem (hq : (q : ℕ) = 0) (u : I) : rootCurr p q Ψ u ∈ (hookClosed p q Ψ).carrier := by
  have hdeg : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  rw [mem_hookClosed, rootCurr, neg_eq_gen p q Ψ (z := (.inr u, .inl q)) hdeg, toComplex, HasOPE.lift_gen,
    Q_hat p q Ψ hdeg]
  -- the ghosts `c^{t,u}` vanish: the degree `-col t` of `E_{tu}` is not positive, since `u` is in the column `0`
  have h1 : ∀ t : Row n I, ghostC p q Ψ t (.inr u) = 0 := fun t => dite_eq_right fun h => by
    change 0 < ((q : ℕ) : ℤ) - ((col q t : ℕ) : ℤ) at h
    omega
  -- in the second sum the ghost needs `col t > 0` and the current `col t ≤ 0`
  have h2 : ∀ t : Row n I, ghostC p q Ψ (.inl q) t = 0 ∨ hatC p q Ψ (.inr u) t = 0 := fun t => by
    by_cases h : 0 < deg q ((.inl q : Row n I), t)
    · exact Or.inr (ite_eq_right (not_le.mpr h))
    · exact Or.inl (dite_eq_right h)
  have h3 : ∀ t : Row n I, character K ((.inr u : Row n I), t) = 0 := fun _ => rfl
  simp only [h1, h3, map_zero, LinearMap.zero_apply, zero_smul, smul_zero, Finset.sum_const_zero, add_zero,
    zero_sub, sub_zero, neg_eq_zero]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases h2 t with h | h
  · rw [h, map_zero, LinearMap.zero_apply, smul_zero]
  · rw [h, map_zero, smul_zero]

/-- **The class of `Ê_{u,r₀}`** in the Drinfeld–Sokolov reduction. -/
def reductionRoot (hq : (q : ℕ) = 0) (u : I) : HookReduction p q Ψ :=
  hookClass p q Ψ ⟨rootCurr p q Ψ u, rootCurr_mem p q Ψ hq u⟩

variable {q}

/-- The class of `Ê_{u,r₀}` is even for an even index `u`. -/
theorem proj_reductionRoot (hq : (q : ℕ) = 0) {u : I} (hu : p u = Parity.even) :
    proj (𝕜 := K) Parity.even (reductionRoot p q Ψ hq u) = reductionRoot p q Ψ hq u := by
  rw [reductionRoot, ← VertexAlgHom.map_proj]
  congr 1
  apply Subtype.ext
  change proj (𝕜 := K) Parity.even (rootCurr p q Ψ u) = rootCurr p q Ψ u
  -- the parity of `Ê_{u,r₀}` is the parity of `u`
  have h := neg_homog (K := K) p q Ψ (.inr u) (.inl q)
  have h1 : rowParity p (.inr u : Row n I) + rowParity p (.inl q : Row n I) = Parity.even := by
    change p u + Parity.even = Parity.even
    rw [hu]
    rfl
  rwa [h1] at h

/-! ### Ad-nilpotence -/

section AdNilpotent

open Twisting (iterProd)

variable {V W : Type*} [AddCommGroup V] [Module K V] [VertexSuperAlgebra K V] [AddCommGroup W] [Module K W]
  [VertexSuperAlgebra K W]

/-- The iterated products with `u` for a list with a first entry `j`: `u₍ⱼ₎` applied last. -/
theorem iterProd_cons (u : V) (j : ℕ) (l : List ℕ) (a : V) :
    iterProd K u (j :: l) a = prod (𝕜 := K) (j : ℤ) u (iterProd K u l a) := rfl

/-- The iterated products with `u` are additive. -/
theorem iterProd_add (u : V) (l : List ℕ) (a b : V) :
    iterProd K u l (a + b) = iterProd K u l a + iterProd K u l b := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons, iterProd_cons, iterProd_cons, ih, map_add]

/-- The iterated products with `u` vanish on zero. -/
theorem iterProd_zero (u : V) (l : List ℕ) : iterProd K u l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons, ih, map_zero]

/-- A homomorphism of vertex superalgebras maps iterated products to iterated products. -/
theorem iterProd_map (f : VertexAlgHom K V W) (u : V) (l : List ℕ) (a : V) :
    iterProd K (f u) l (f a) = f (iterProd K u l a) := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons, iterProd_cons, ih, VertexAlgHom.map_prod]

/-- **Ad-nilpotence passes to the image under a surjective homomorphism.** -/
theorem isAdNilpotent_map {u : V} (h : IsAdNilpotent K u) (f : VertexAlgHom K V W)
    (hf : Function.Surjective f) : IsAdNilpotent K (f u) := by
  intro b
  obtain ⟨a, rfl⟩ := hf b
  obtain ⟨N, hN⟩ := h a
  exact ⟨N, fun l hl => by rw [iterProd_map, hN l hl, map_zero]⟩

/-- The iterated products in a vertex subalgebra are those of the vertex superalgebra. -/
theorem val_iterProd (S : VertexSubalgebra K V) (u : S.carrier) (l : List ℕ) (a : S.carrier) :
    (iterProd K u l a).1 = iterProd K u.1 l a.1 := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [iterProd_cons, iterProd_cons, ← ih]; rfl

/-- **Ad-nilpotence passes to a vertex subalgebra.** -/
theorem isAdNilpotent_subalgebra {S : VertexSubalgebra K V} {u : V} (hu : u ∈ S.carrier)
    (h : IsAdNilpotent K u) : IsAdNilpotent K (⟨u, hu⟩ : S.carrier) := by
  intro a
  obtain ⟨N, hN⟩ := h a.1
  exact ⟨N, fun l hl => Subtype.ext ((val_iterProd S ⟨u, hu⟩ l a).trans (hN l hl))⟩

/-- **A generator of weight zero is ad-nilpotent.** For a grading of the generators by weights, the nonnegative
products with a generator of weight zero lower the weight by at least one unit, and the weights are not
negative. -/
theorem isAdNilpotent_gen {G : Type*} {D : LinearOPE K G} (w : Weight D) (hs : 0 < w.scale) {g : G}
    (hg : w.wt g = 0) : IsAdNilpotent K (Voa.gen D g) := by
  have : CharZero K := algebraRat.charZero K
  -- the products with the nonnegative modes `j ∈ l` lower the weight by `scale * ∑ (j + 1)`
  have h1 : ∀ (l : List ℕ) (m : ℤ) (v : D.Voa), w.energy v = (m : K) • v →
      w.energy (iterProd K (Voa.gen D g) l v) =
        ((m - (w.scale : ℤ) * ((l.sum + l.length : ℕ) : ℤ) : ℤ) : K) • iterProd K (Voa.gen D g) l v := by
    intro l
    induction l with
    | nil =>
      intro m v hv
      show w.energy v = _ • v
      simpa using hv
    | cons j l ih =>
      intro m v hv
      rw [iterProd_cons, Voa.prod_gen, Weight.energy_op, ih m v hv, map_smul, ← add_smul]
      congr 1
      simp only [Weight.deg, hg, List.sum_cons, List.length_cons]
      push_cast
      ring
  -- a vector of negative weight is zero
  have h2 : ∀ (c : ℤ) (v : D.Voa), c < 0 → w.energy v = (c : K) • v → v = 0 := fun c v hc hv => by
    have h := Weight.eigenspace_eq_bot w (c := (c : K)) fun k hk => by
      have h3 : ((k : ℤ) : K) = (c : K) := by exact_mod_cast hk
      have := Int.cast_injective h3
      omega
    have hv' : v ∈ Module.End.eigenspace w.energy (c : K) := Module.End.mem_eigenspace_iff.mpr hv
    rw [h] at hv'
    exact (Submodule.mem_bot K).mp hv'
  intro a
  -- every vector is a sum of vectors of given weights
  have ha : a ∈ ⨆ m, w.wtSpace m := by rw [Weight.iSup_wtSpace]; exact Submodule.mem_top
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ l : List ℕ, N ≤ l.length → iterProd K (Voa.gen D g) l a = 0 := by
    refine Submodule.iSup_induction _ (motive := fun x => ∃ N : ℕ, ∀ l : List ℕ, N ≤ l.length →
      iterProd K (Voa.gen D g) l x = 0) ha (fun m v hv => ⟨m + 1, fun l hl => ?_⟩)
        ⟨0, fun l _ => iterProd_zero _ l⟩ fun x y ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ => ⟨max N₁ N₂, fun l hl => by
          rw [iterProd_add, h₁ l (le_of_max_le_left hl), h₂ l (le_of_max_le_right hl), add_zero]⟩
    refine h2 _ _ ?_ (h1 l m v (by rw [(w.mem_wtSpace).mp hv]; norm_cast))
    have h4 : l.sum + l.length ≤ w.scale * (l.sum + l.length) := Nat.le_mul_of_pos_left _ hs
    have h5 : ((l.sum + l.length : ℕ) : ℤ) ≤ (w.scale : ℤ) * ((l.sum + l.length : ℕ) : ℤ) := by exact_mod_cast h4
    have h6 : (m : ℤ) + 1 ≤ ((l.sum + l.length : ℕ) : ℤ) := by
      have : m + 1 ≤ l.sum + l.length := by omega
      exact_mod_cast this
    linarith
  exact ⟨N, fun l hl => hN l hl.ge⟩

end AdNilpotent

/-- The number of indices of `I` in a row: one for the rows of `I`, zero for the rows of the block. -/
def rowCharge : Row n I → ℕ := Sum.elim (fun _ => 0) fun _ => 1

omit [Fintype I] [DecidableEq I] in
/-- The number of indices of `I` in a row is at most one. -/
theorem rowCharge_le_one (r : Row n I) : rowCharge r ≤ 1 := by
  cases r <;> simp [rowCharge]

variable (q) in
/-- **The weight minus the charge** of the hatted currents, in units of `1/2`: `Ê_rs` has
`1 + col r - col s - ([r ∈ I] - [s ∈ I])`. It is compatible with the operator products, and the currents
`Ê_{u,r_q}`, `u ∈ I`, have the weight zero. -/
def rootWeight : Weight (negOPE p q Ψ) where
  scale := 2
  wt x := 2 * ((1 + (col q x.1.1 : ℕ) + rowCharge x.1.2) - ((col q x.1.2 : ℕ) + rowCharge x.1.1))
  lin x y c hc := by
    have h0 := Finsupp.mem_support_iff.mp hc
    change ((glBracket (R := K) (rowParity (n := n) p) x.1 y.1).subtypeDomain fun z => deg q z ≤ 0) c ≠ 0 at h0
    rw [Finsupp.subtypeDomain_apply] at h0
    have h : c.1 ∈ (glBracket (R := K) (rowParity (n := n) p) x.1 y.1).support := Finsupp.mem_support_iff.mpr h0
    have hx := x.2
    have hy := y.2
    unfold deg at hx hy
    have r1 := rowCharge_le_one x.1.1
    have r2 := rowCharge_le_one x.1.2
    have r3 := rowCharge_le_one y.1.1
    have r4 := rowCharge_le_one y.1.2
    -- the bracket of `E_{ab}` and `E_{cd}` contains `E_{ad}` or `E_{cb}`; weights and charges add up
    rcases mem_support_glBracket h with ⟨e, he⟩ | ⟨e, he⟩
    · have e1 : rowCharge x.1.2 = rowCharge y.1.1 := congrArg rowCharge e
      have e2 : (col q x.1.2 : ℕ) = col q y.1.1 := congrArg (fun r => (col q r : ℕ)) e
      have hc1 : c.1.1 = x.1.1 := by rw [he]
      have hc2 : c.1.2 = y.1.2 := by rw [he]
      rw [hc1, hc2]
      omega
    · have e1 : rowCharge y.1.2 = rowCharge x.1.1 := congrArg rowCharge e
      have e2 : (col q y.1.2 : ℕ) = col q x.1.1 := congrArg (fun r => (col q r : ℕ)) e
      have hc1 : c.1.1 = y.1.1 := by rw [he]
      have hc2 : c.1.2 = x.1.2 := by rw [he]
      rw [hc1, hc2]
      omega
  simple _ _ _ := rfl
  double x y h := by
    change columnForm p q Ψ x.1 y.1 = 0
    unfold columnForm
    split_ifs with hc
    · obtain ⟨hdx, hdy, -⟩ := hc
      unfold deg at hdx hdy
      have r1 := rowCharge_le_one x.1.1
      have r2 := rowCharge_le_one x.1.2
      have r3 := rowCharge_le_one y.1.1
      have r4 := rowCharge_le_one y.1.2
      -- the form pairs `E_ab` with `E_ba`, and the diagonal units among themselves; then the weights add up to two
      have hS : strForm (rowParity (n := n) p) x.1 y.1 = (0 : K) := ite_eq_right fun ⟨e1, e2⟩ => h <| by
        have e3 : rowCharge x.1.2 = rowCharge y.1.1 := congrArg rowCharge e1
        have e4 : rowCharge x.1.1 = rowCharge y.1.2 := congrArg rowCharge e2
        have e5 : (col q x.1.2 : ℕ) = col q y.1.1 := congrArg (fun r => (col q r : ℕ)) e1
        have e6 : (col q x.1.1 : ℕ) = col q y.1.2 := congrArg (fun r => (col q r : ℕ)) e2
        omega
      have hT : strace (rowParity (n := n) p) x.1 * strace (rowParity (n := n) p) y.1 = (0 : K) := by
        by_cases ex : x.1.1 = x.1.2
        · by_cases ey : y.1.1 = y.1.2
          · exfalso
            apply h
            have e3 : rowCharge x.1.1 = rowCharge x.1.2 := congrArg rowCharge ex
            have e4 : rowCharge y.1.1 = rowCharge y.1.2 := congrArg rowCharge ey
            have e5 : (col q x.1.1 : ℕ) = col q x.1.2 := congrArg (fun r => (col q r : ℕ)) ex
            have e6 : (col q y.1.1 : ℕ) = col q y.1.2 := congrArg (fun r => (col q r : ℕ)) ey
            omega
          · rw [show strace (rowParity (n := n) p) y.1 = (0 : K) from ite_eq_right ey, mul_zero]
        · rw [show strace (rowParity (n := n) p) x.1 = (0 : K) from ite_eq_right ex, zero_mul]
      rw [hS, hT, mul_zero, add_zero]
    · rfl

/-- **The currents `Ê_{u,r_q}` are ad-nilpotent** in the affine algebra of the parabolic subalgebra: they have the
weight zero for `rootWeight`. -/
theorem isAdNilpotent_rootCurr (u : I) : IsAdNilpotent K (rootCurr p q Ψ u) := by
  rw [rootCurr, neg_eq_gen p q Ψ (z := (.inr u, .inl q)) (sub_self _).le]
  refine isAdNilpotent_gen (rootWeight p q Ψ) two_pos ?_
  show 2 * ((1 + (q : ℕ) + 0) - ((q : ℕ) + 1)) = 0
  omega

/-- **The class of `Ê_{u,r₀}` is ad-nilpotent** on the reduction. -/
theorem isAdNilpotent_reductionRoot (hq : (q : ℕ) = 0) (u : I) : IsAdNilpotent K (reductionRoot p q Ψ hq u) :=
  isAdNilpotent_map (isAdNilpotent_subalgebra (rootCurr_mem p q Ψ hq u) (isAdNilpotent_rootCurr p Ψ u))
    (hookClass p q Ψ) (hookClass_bijective p q Ψ).2

/-- **The nonnegative products of two classes `Ê_{u,r₀}`, `Ê_{v,r₀}` vanish.** -/
theorem prod_reductionRoot (hq : (q : ℕ) = 0) (u v : I) (l : ℕ) :
    prod (𝕜 := K) (l : ℤ) (reductionRoot p q Ψ hq u) (reductionRoot p q Ψ hq v) = 0 := by
  rw [reductionRoot, reductionRoot, ← VertexAlgHom.map_prod, ← map_zero (hookClass p q Ψ)]
  congr 1
  apply Subtype.ext
  change prod (𝕜 := K) (l : ℤ) (rootCurr p q Ψ u) (rootCurr p q Ψ v) = 0
  have hu : deg q ((.inr u : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  have hv : deg q ((.inr v : Row n I), (.inl q : Row n I)) ≤ 0 := (sub_self _).le
  rcases l with _ | _ | l
  · -- the bracket `[E_{u r₀}, E_{v r₀}]` vanishes
    change prod (𝕜 := K) 0 (neg p q Ψ (.inr u) (.inl q)) (neg p q Ψ (.inr v) (.inl q)) = 0
    rw [neg_zero p q Ψ hu hv]
    simp
  · -- the invariant form vanishes on the pair
    change prod (𝕜 := K) 1 (neg p q Ψ (.inr u) (.inl q)) (neg p q Ψ (.inr v) (.inl q)) = 0
    rw [neg_one p q Ψ hu hv]
    simp [columnForm, strForm, strace]
  · exact neg_ge_two p q Ψ hu hv (by omega)

/-- **The modes of the classes `Ê_{u,r₀}` for even `u` commute** on every module over the reduction. -/
theorem commute_act_reductionRoot (hq : (q : ℕ) = 0) {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexSuperModule K (HookReduction p q Ψ) M) {u v : I} (hu : p u = Parity.even) (k l : ℤ) :
    Commute (S.act k (reductionRoot p q Ψ hq u)) (S.act l (reductionRoot p q Ψ hq v)) := by
  -- the commutator is a sum of the modes of the nonnegative products, which vanish
  refine LinearMap.ext fun w => ?_
  have h := Twisting.adOp_act_apply S (proj_reductionRoot p Ψ hq hu) k (reductionRoot p q Ψ hq v) l w
  rw [finiteSum_eq_zero fun j => by rw [prod_reductionRoot, map_zero, LinearMap.zero_apply, smul_zero],
    Twisting.adOp_apply, LinearMap.sub_apply, sub_eq_zero] at h
  exact h

/-! ### The charge -/

variable (q) in
/-- **The charge vector** `J = ∑_{a ∈ I} E_aa` of the reduction. Its zero mode is the charge on every module. -/
def reductionCharge : HookReduction p q Ψ := ∑ a, reductionCurr p q Ψ (a, a)

/-- **The charge on a module**: `[J₍₀₎, a₍ₖ₎] = c a₍ₖ₎` if `J₍₀₎a = c a` in the reduction, on every module. -/
theorem act_reductionCharge {M : Type*} [AddCommGroup M] [Module K M]
    (S : VertexSuperModule K (HookReduction p q Ψ) M) {a : HookReduction p q Ψ} {c : K}
    (ha : prod (𝕜 := K) 0 (reductionCharge p q Ψ) a = c • a) (k : ℤ) (v : M) :
    S.act 0 (reductionCharge p q Ψ) (S.act k a v) =
      S.act k a (S.act 0 (reductionCharge p q Ψ) v) + c • S.act k a v := by
  -- the charge vector is even, so the commutator formula has no sign, and only the term `j = 0` survives for `P = 0`
  have hJ : proj (𝕜 := K) Parity.even (reductionCharge p q Ψ) = reductionCharge p q Ψ := by
    rw [reductionCharge, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := (reductionCurrents p q Ψ).par (b, b)
    rwa [show (Cohomology.GlSuper.gl K p).par (b, b) = Parity.even from Parity.add_self _] at h
  have h := Twisting.adOp_act_apply S hJ 0 a k v
  rw [Twisting.adOp_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    finiteSum_eq_single 0 fun j hj => by
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      rw [Int.cast_zero, genChoose_zero_succ, zero_smul]] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h, Nat.cast_zero, Int.cast_zero, genChoose_zero_right, one_smul, zero_add, sub_zero, ha, map_smul,
    LinearMap.smul_apply, add_comm]

/-- The currents of `𝔤𝔩(M|L)` have the charge `0`. -/
theorem prod_reductionCharge_curr (x : I × I) :
    prod (𝕜 := K) 0 (reductionCharge p q Ψ) (reductionCurr p q Ψ x) = (0 : K) • reductionCurr p q Ψ x := by
  -- the zero mode of `E_bb` multiplies `E_x` by `δ_{b x₁} - δ_{x₂ b}`, and the sum over `b` is zero
  have h : ∀ b, prod (𝕜 := K) 0 (reductionCurr p q Ψ (b, b)) (reductionCurr p q Ψ x) =
      (Cohomology.GlSuper.diagWt b x : K) • reductionCurr p q Ψ x := fun b => by
    have h1 := (reductionCurrents p q Ψ).zero (b, b) x
    change prod (𝕜 := K) 0 (reductionCurr p q Ψ (b, b)) (reductionCurr p q Ψ x) =
      ∑ l, _ • reductionCurr p q Ψ l at h1
    rw [h1]
    simp only [Cohomology.GlSuper.f_diag, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [reductionCharge, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_smul]
  congr 1
  simp [Cohomology.GlSuper.diagWt]

/-- The classes `Ê_{u,r₀}` have the charge `1`. -/
theorem prod_reductionCharge_root (hq : (q : ℕ) = 0) (u : I) :
    prod (𝕜 := K) 0 (reductionCharge p q Ψ) (reductionRoot p q Ψ hq u) = (1 : K) • reductionRoot p q Ψ hq u := by
  -- the zero mode of `E_bb` multiplies `Ê_{u,r₀}` by `δ_{bu}`
  have h : ∀ b, prod (𝕜 := K) 0 (reductionCurr p q Ψ (b, b)) (reductionRoot p q Ψ hq u) =
      (Cohomology.GlSuper.diagWt (.inr b : Row n I) ((.inr u : Row n I), (.inl q : Row n I)) : K) •
        reductionRoot p q Ψ hq u := fun b => by
    rw [reductionCurr, reductionRoot, ← VertexAlgHom.map_prod, ← map_smul]
    congr 1
    apply Subtype.ext
    change prod (𝕜 := K) 0 (innerCurr p q Ψ (b, b)) (rootCurr p q Ψ u) = _ • rootCurr p q Ψ u
    rw [rootCurr, neg_eq_gen p q Ψ (z := (.inr u, .inl q)) (sub_self _).le, innerCurr_diag]
  rw [reductionCharge, map_sum, LinearMap.sum_apply, Finset.sum_congr rfl fun b _ => h b, ← Finset.sum_smul]
  congr 1
  simp [Cohomology.GlSuper.diagWt]

/-! ### The list of the twist data -/

variable (q)

/-- **The twist datum of `Ê_{u,r₀}(-m)`**: the class `Ê_{u,r₀}` with the flowed mode `g q - m`. -/
def rootDatum (hq : (q : ℕ) = 0) (g : Fin n → ℕ) (u : {u : I // p u = Parity.even}) (m : ℕ) :
    TwistDatum K (HookReduction p q Ψ) where
  u := reductionRoot p q Ψ hq u.1
  P := (g q : ℤ) - m
  even := proj_reductionRoot p Ψ hq u.2
  nil := isAdNilpotent_reductionRoot p Ψ hq u.1

/-- **The twist data of the reduction with the flow `g`**: the data `(Ê_{u,r₀}, g q - m)` for the even indices `u ∈ I`
and `1 ≤ m ≤ g q`. They invert the unflowed modes `e_{u,m} = Ê_{u,r₀}(-m)`. -/
def twistData (hq : (q : ℕ) = 0) (g : Fin n → ℕ) : List (TwistDatum K (HookReduction p q Ψ)) :=
  (evenIndices p).flatMap fun u => (List.range (g q)).map fun i => rootDatum p q Ψ hq g u (i + 1)

/-- The number of the twist data is `M α`, the number of the even indices times the value `α = g q` of the flow. -/
theorem length_twistData (hq : (q : ℕ) = 0) (g : Fin n → ℕ) :
    (twistData p q Ψ hq g).length = evenCount p * g q := by
  rw [twistData, List.length_flatMap]
  simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  rw [evenIndices, Finset.length_toList, Finset.card_univ, Fintype.card_subtype, evenCount]

/-- Every twist datum is a datum `(Ê_{u,r₀}, g q - m)` with `1 ≤ m ≤ g q`. -/
theorem mem_twistData (hq : (q : ℕ) = 0) (g : Fin n → ℕ) {D : TwistDatum K (HookReduction p q Ψ)}
    (hD : D ∈ twistData p q Ψ hq g) :
    ∃ (u : {u : I // p u = Parity.even}) (m : ℕ), 1 ≤ m ∧ m ≤ g q ∧ D = rootDatum p q Ψ hq g u m := by
  obtain ⟨u, -, hu⟩ := List.mem_flatMap.mp hD
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hu
  exact ⟨u, i + 1, Nat.le_add_left 1 i, List.mem_range.mp hi, rfl⟩

/-- For the flow zero on the column `q` there are no twist data. -/
theorem twistData_eq_nil (hq : (q : ℕ) = 0) {g : Fin n → ℕ} (h0 : g q = 0) : twistData p q Ψ hq g = [] := by
  simp [twistData, h0]

end W1Infinity.BRST.Hook

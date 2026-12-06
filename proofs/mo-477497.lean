import OMAStatements.S_mo_477497
import Mathlib

/-!
Original Lean 4 proof of MathOverflow 477497 (Twin circles in a quadrilateral):
the circumcenters `O₁, O₂, O₃, O₄` of the four triangles `EAD, EBC, FAB, FCD` of a complete
quadrilateral lie on a single circle (the Steiner / Miquel circle, center `Z`, radius `R`),
and the circles `(E, O₁, O₂)` and `(F, O₃, O₄)` have centers `X = O₁ + O₂ - Z` and
`Y = O₃ + O₄ - Z` and the exact same radius `R`.

Proof architecture:
1. Extract 2D coordinate collinearity (`det2 = 0`), non-collinearity (`det2 ≠ 0`), and
   squared-distance equalities from the Euclidean / affine hypotheses.
2. Apply an orientation-preserving similarity sending `E ↦ (0, 0)` and `A ↦ (1, 0)` to obtain
   explicit rational coordinates for `F, O₁, O₂, O₃, O₄` in terms of `(b, c, d₁, d₂)`.
3. Exhibit the explicit circumcenter `X` of `(E, O₁, O₂)`, set `Z = O₁ + O₂ - X` and
   `Y = O₃ + O₄ - Z`, verify all squared-distance identities algebraically, and pull back via
   the inverse similarity.

Prior work: Classic complete-quadrilateral Steiner / Miquel circle geometry discussed in
MathOverflow 477497 (https://mathoverflow.net/questions/477497, posed by @LordMike).
-/

namespace MO477497Proof

private def d2 (p q : ℝ × ℝ) : ℝ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

private def det2 (p q r : ℝ × ℝ) : ℝ :=
  (q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)

private def toPair (p : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (p 0, p 1)

private noncomputable def ofPair (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![p.1, p.2]

private lemma toPair_ofPair (p : ℝ × ℝ) : toPair (ofPair p) = p := by
  ext <;> simp [toPair, ofPair]

private lemma dist_sq_eq_d2 (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = d2 (toPair p) (toPair q) := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [d2, toPair, Real.dist_eq, sq_abs]

private lemma dist_eq_of_d2_eq {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (h : d2 (toPair p) (toPair q) = d2 (toPair p') (toPair q')) :
    dist p q = dist p' q' := by
  have hsq : dist p q ^ 2 = dist p' q' ^ 2 := by
    rw [dist_sq_eq_d2, dist_sq_eq_d2, h]
  nlinarith [dist_nonneg (x := p) (y := q), dist_nonneg (x := p') (y := q')]

private lemma d2_eq_of_dist_eq {p q p' q' : EuclideanSpace ℝ (Fin 2)}
    (h : dist p q = dist p' q') :
    d2 (toPair p) (toPair q) = d2 (toPair p') (toPair q') := by
  rw [← dist_sq_eq_d2, ← dist_sq_eq_d2, h]

private lemma det2_eq_zero_of_mem_line {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : P ∈ line[ℝ, Q, R]) :
    det2 (toPair P) (toPair Q) (toPair R) = 0 := by
  rcases mem_affineSpan_pair_iff_exists_lineMap_eq.mp h with ⟨t, ht⟩
  have h0 : (1 - t) * Q 0 + t * R 0 = P 0 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) ht
    simpa [AffineMap.lineMap_apply_module] using this
  have h1 : (1 - t) * Q 1 + t * R 1 = P 1 := by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) ht
    simpa [AffineMap.lineMap_apply_module] using this
  dsimp [det2, toPair]
  rw [← h0, ← h1]
  ring

private lemma det2_ne_zero_of_affineIndependent {P Q R : EuclideanSpace ℝ (Fin 2)}
    (h : AffineIndependent ℝ ![P, Q, R]) :
    det2 (toPair P) (toPair Q) (toPair R) ≠ 0 := by
  intro hdet
  dsimp [det2, toPair] at hdet
  have hQP : Q ≠ P := by
    have hne := h.injective.ne (by decide : (1 : Fin 3) ≠ 0)
    simpa using hne
  have hor : Q 0 - P 0 ≠ 0 ∨ Q 1 - P 1 ≠ 0 := by
    by_contra hboth
    push Not at hboth
    apply hQP
    ext i
    fin_cases i
    · change Q 0 = P 0; linarith [hboth.1]
    · change Q 1 = P 1; linarith [hboth.2]
  have hdep : ∀ α : ℝ, (α * (Q 0 - P 0) = R 0 - P 0) → (α * (Q 1 - P 1) = R 1 - P 1) → False := by
    intro α hα0 hα1
    let w : Fin 3 → ℝ := ![α - 1, -α, 1]
    have hsum : ∑ i : Fin 3, w i = 0 := by
      simp [w, Fin.sum_univ_three]; ring
    have hvsub : ∑ e : Fin 3, w e • ![P, Q, R] e = 0 := by
      ext i
      fin_cases i
      · change (∑ e : Fin 3, w e • ![P, Q, R] e) 0 = 0
        simp [w, Fin.sum_univ_three]; linarith
      · change (∑ e : Fin 3, w e • ![P, Q, R] e) 1 = 0
        simp [w, Fin.sum_univ_three]; linarith
    have hw2 : w 2 = 0 := (affineIndependent_iff.mp h) Finset.univ w hsum hvsub 2 (Finset.mem_univ 2)
    simp [w] at hw2
  rcases hor with h0 | h1
  · refine hdep ((R 0 - P 0) / (Q 0 - P 0)) ?_ ?_
    · field_simp [h0]
    · field_simp [h0]; linarith
  · refine hdep ((R 1 - P 1) / (Q 1 - P 1)) ?_ ?_
    · field_simp [h1]; linarith
    · field_simp [h1]

private lemma circumcenter_unique {p q r o o' : ℝ × ℝ}
    (hdet : det2 p q r ≠ 0)
    (ho1 : d2 o p = d2 o q) (ho2 : d2 o p = d2 o r)
    (ho'1 : d2 o' p = d2 o' q) (ho'2 : d2 o' p = d2 o' r) :
    o = o' := by
  dsimp [d2] at ho1 ho2 ho'1 ho'2
  dsimp [det2] at hdet
  have e1 : (q.1 - p.1) * (o.1 - o'.1) + (q.2 - p.2) * (o.2 - o'.2) = 0 := by linarith
  have e2 : (r.1 - p.1) * (o.1 - o'.1) + (r.2 - p.2) * (o.2 - o'.2) = 0 := by linarith
  have hx : ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) * (o.1 - o'.1) = 0 := by
    linear_combination (r.2 - p.2) * e1 - (q.2 - p.2) * e2
  have hy : ((q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)) * (o.2 - o'.2) = 0 := by
    linear_combination -(r.1 - p.1) * e1 + (q.1 - p.1) * e2
  have h1 : o.1 - o'.1 = 0 := (mul_eq_zero.mp hx).resolve_left hdet
  have h2 : o.2 - o'.2 = 0 := (mul_eq_zero.mp hy).resolve_left hdet
  exact Prod.ext (by linarith) (by linarith)

private lemma normalized_twin_circles
    (b c d₁ d₂ : ℝ)
    (hb0 : b ≠ 0) (hb1 : b ≠ 1) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (hd2 : d₂ ≠ 0) (hcb : c - b ≠ 0)
    (O₁ O₂ O₃ O₄ : ℝ × ℝ)
    (hO₁ : d2 O₁ (0, 0) = d2 O₁ (1, 0) ∧ d2 O₁ (0, 0) = d2 O₁ (d₁, d₂))
    (hO₂ : d2 O₂ (0, 0) = d2 O₂ (b, 0) ∧ d2 O₂ (0, 0) = d2 O₂ (c * d₁, c * d₂))
    (hO₃ : d2 O₃ (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b)) = d2 O₃ (1, 0) ∧
           d2 O₃ (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b)) = d2 O₃ (b, 0))
    (hO₄ : d2 O₄ (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b)) = d2 O₄ (c * d₁, c * d₂) ∧
           d2 O₄ (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b)) = d2 O₄ (d₁, d₂)) :
    ∃ X Y Z : ℝ × ℝ,
      let F : ℝ × ℝ := (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b))
      d2 X O₁ = d2 X (0, 0) ∧ d2 X O₂ = d2 X (0, 0) ∧
      d2 Y F = d2 X (0, 0) ∧ d2 Y O₃ = d2 X (0, 0) ∧ d2 Y O₄ = d2 X (0, 0) ∧
      d2 Z O₁ = d2 X (0, 0) ∧ d2 Z O₂ = d2 X (0, 0) ∧ d2 Z O₃ = d2 X (0, 0) ∧ d2 Z O₄ = d2 X (0, 0) := by
  let r2 : ℝ := d₁ ^ 2 + d₂ ^ 2
  let W : ℝ := (c * r2 - (b + c) * d₁ + b) / (2 * d₂ * (c - b))
  let F : ℝ × ℝ := (1 + c * (1 - b) * (d₁ - 1) / (c - b), c * (1 - b) * d₂ / (c - b))
  let P₁ : ℝ × ℝ := (1 / 2, (r2 - d₁) / (2 * d₂))
  let P₂ : ℝ × ℝ := (b / 2, (c * r2 - b * d₁) / (2 * d₂))
  let P₃ : ℝ × ℝ := ((1 + b) / 2, (1 - b) * W)
  let P₄ : ℝ × ℝ := (((1 + c) / 2) * d₁ - (1 - c) * W * d₂, ((1 + c) / 2) * d₂ + (1 - c) * W * d₁)
  have hEq1 : O₁ = P₁ := by
    apply circumcenter_unique (p := (0, 0)) (q := (1, 0)) (r := (d₁, d₂))
    · dsimp [det2]; simp [hd2]
    · exact hO₁.1
    · exact hO₁.2
    · dsimp [d2, P₁, r2]; field_simp [hd2]; ring
    · dsimp [d2, P₁, r2]; field_simp [hd2]; ring
  have hEq2 : O₂ = P₂ := by
    apply circumcenter_unique (p := (0, 0)) (q := (b, 0)) (r := (c * d₁, c * d₂))
    · dsimp [det2]
      have hne : b * (c * d₂) ≠ 0 := mul_ne_zero hb0 (mul_ne_zero hc0 hd2)
      simpa using hne
    · exact hO₂.1
    · exact hO₂.2
    · dsimp [d2, P₂, r2]; field_simp [hd2]; ring
    · dsimp [d2, P₂, r2]; field_simp [hd2]; ring
  have hEq3 : O₃ = P₃ := by
    apply circumcenter_unique (p := F) (q := (1, 0)) (r := (b, 0))
    · dsimp [det2, F]
      have hnum : c * (1 - b) ^ 2 * d₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hc0 (pow_ne_zero 2 (sub_ne_zero.mpr hb1.symm))) hd2
      have hval : (1 - (1 + c * (1 - b) * (d₁ - 1) / (c - b))) * (0 - c * (1 - b) * d₂ / (c - b)) -
          (0 - c * (1 - b) * d₂ / (c - b)) * (b - (1 + c * (1 - b) * (d₁ - 1) / (c - b))) =
          -(c * (1 - b) ^ 2 * d₂) / (c - b) := by
        field_simp [hcb]; ring
      rw [hval]
      exact div_ne_zero (neg_ne_zero.mpr hnum) hcb
    · exact hO₃.1
    · exact hO₃.2
    · dsimp [d2, P₃, F, W, r2]; field_simp [hd2, hcb]; ring
    · dsimp [d2, P₃, F, W, r2]; field_simp [hd2, hcb]; ring
  have hEq4 : O₄ = P₄ := by
    apply circumcenter_unique (p := F) (q := (c * d₁, c * d₂)) (r := (d₁, d₂))
    · dsimp [det2, F]
      have hnum : b * (c - 1) ^ 2 * d₂ ≠ 0 :=
        mul_ne_zero (mul_ne_zero hb0 (pow_ne_zero 2 (sub_ne_zero.mpr hc1))) hd2
      have hval : (c * d₁ - (1 + c * (1 - b) * (d₁ - 1) / (c - b))) * (d₂ - c * (1 - b) * d₂ / (c - b)) -
          (c * d₂ - c * (1 - b) * d₂ / (c - b)) * (d₁ - (1 + c * (1 - b) * (d₁ - 1) / (c - b))) =
          b * (c - 1) ^ 2 * d₂ / (c - b) := by
        field_simp [hcb]; ring
      rw [hval]
      exact div_ne_zero hnum hcb
    · exact hO₄.1
    · exact hO₄.2
    · dsimp [d2, P₄, F, W, r2]; field_simp [hd2, hcb]; ring
    · dsimp [d2, P₄, F, W, r2]; field_simp [hd2, hcb]; ring
  let X : ℝ × ℝ :=
    (((r2 - 2 * d₁ + 1) * (c * r2 - b * d₁) -
        (c ^ 2 * r2 - 2 * b * c * d₁ + b ^ 2) * (r2 - d₁)) / (4 * d₂ ^ 2 * (c - b)),
      ((c ^ 2 - b) * r2 - 2 * b * (c - 1) * d₁ + b * (b - 1)) / (4 * d₂ * (c - b)))
  let Z : ℝ × ℝ := (P₁.1 + P₂.1 - X.1, P₁.2 + P₂.2 - X.2)
  let Y : ℝ × ℝ := (P₃.1 + P₄.1 - Z.1, P₃.2 + P₄.2 - Z.2)
  have hXO1 : d2 X P₁ = d2 X (0, 0) := by
    dsimp [d2, X, P₁, r2]; field_simp [hd2, hcb]; ring
  have hXO2 : d2 X P₂ = d2 X (0, 0) := by
    dsimp [d2, X, P₂, r2]; field_simp [hd2, hcb]; ring
  have hZO1 : d2 Z P₁ = d2 X (0, 0) := by
    have hpar : d2 Z P₁ = d2 X P₂ := by dsimp [d2, Z]; ring
    rw [hpar, hXO2]
  have hZO2 : d2 Z P₂ = d2 X (0, 0) := by
    have hpar : d2 Z P₂ = d2 X P₁ := by dsimp [d2, Z]; ring
    rw [hpar, hXO1]
  have hZO3 : d2 Z P₃ = d2 X (0, 0) := by
    dsimp [d2, Z, X, P₁, P₂, P₃, W, r2]; field_simp [hd2, hcb]; ring
  have hZO4 : d2 Z P₄ = d2 X (0, 0) := by
    dsimp [d2, Z, X, P₁, P₂, P₄, W, r2]; field_simp [hd2, hcb]; ring
  have hYO3 : d2 Y P₃ = d2 X (0, 0) := by
    have hpar : d2 Y P₃ = d2 Z P₄ := by dsimp [d2, Y]; ring
    rw [hpar, hZO4]
  have hYO4 : d2 Y P₄ = d2 X (0, 0) := by
    have hpar : d2 Y P₄ = d2 Z P₃ := by dsimp [d2, Y]; ring
    rw [hpar, hZO3]
  have hYF : d2 Y F = d2 X (0, 0) := by
    dsimp [d2, Y, Z, X, F, P₁, P₂, P₃, P₄, W, r2]; field_simp [hd2, hcb]; ring
  refine ⟨X, Y, Z, ?_⟩
  rw [hEq1, hEq2, hEq3, hEq4]
  exact ⟨hXO1, hXO2, hYF, hYO3, hYO4, hZO1, hZO2, hZO3, hZO4⟩

private lemma solve_f_eq {bb cc d₁ d₂ fx fy : ℝ}
    (h1 : (1 - fx) * (d₂ - fy) - (0 - fy) * (d₁ - fx) = 0)
    (h2 : (bb - fx) * (cc * d₂ - fy) - (0 - fy) * (cc * d₁ - fx) = 0) :
    (cc - bb) * fy = cc * (1 - bb) * d₂ := by
  linear_combination -cc * h1 + h2

private lemma pair_twin_circles
    (a b c d e f o₁ o₂ o₃ o₄ : ℝ × ℝ)
    (heab : det2 e a b = 0) (hecd : det2 e c d = 0)
    (hfad : det2 f a d = 0) (hfbc : det2 f b c = 0)
    (hiEAD : det2 e a d ≠ 0) (hiEBC : det2 e b c ≠ 0)
    (hiFAB : det2 f a b ≠ 0) (hiFCD : det2 f c d ≠ 0)
    (ho₁ : d2 o₁ e = d2 o₁ a ∧ d2 o₁ e = d2 o₁ d)
    (ho₂ : d2 o₂ e = d2 o₂ b ∧ d2 o₂ e = d2 o₂ c)
    (ho₃ : d2 o₃ f = d2 o₃ a ∧ d2 o₃ f = d2 o₃ b)
    (ho₄ : d2 o₄ f = d2 o₄ c ∧ d2 o₄ f = d2 o₄ d) :
    ∃ X Y Z : ℝ × ℝ,
      d2 X o₁ = d2 X e ∧ d2 X o₂ = d2 X e ∧
      d2 Y f = d2 X e ∧ d2 Y o₃ = d2 X e ∧ d2 Y o₄ = d2 X e ∧
      d2 Z o₁ = d2 X e ∧ d2 Z o₂ = d2 X e ∧ d2 Z o₃ = d2 X e ∧ d2 Z o₄ = d2 X e := by
  set u : ℝ := a.1 - e.1 with hu_def
  set v : ℝ := a.2 - e.2 with hv_def
  set s : ℝ := u ^ 2 + v ^ 2 with hs_def
  have hs : s ≠ 0 := by
    intro hs0
    have hu : u = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, hs_def]
    have hv : v = 0 := by nlinarith [sq_nonneg u, sq_nonneg v, hs_def]
    apply hiEAD
    dsimp [det2]
    rw [← hu_def, ← hv_def, hu, hv]; ring
  let T : ℝ × ℝ → ℝ × ℝ := fun p =>
    ((u * (p.1 - e.1) + v * (p.2 - e.2)) / s, (-v * (p.1 - e.1) + u * (p.2 - e.2)) / s)
  let Tinv : ℝ × ℝ → ℝ × ℝ := fun q =>
    (e.1 + u * q.1 - v * q.2, e.2 + v * q.1 + u * q.2)
  have hTe : T e = (0, 0) := by ext <;> dsimp [T] <;> ring
  have hTa : T a = (1, 0) := by
    ext
    · dsimp [T]; rw [← hu_def, ← hv_def]; field_simp [hs]; rw [hs_def]
    · dsimp [T]; rw [← hu_def, ← hv_def]; field_simp [hs]; ring
  have hTinvT : ∀ p, Tinv (T p) = p := by
    intro p
    ext <;> dsimp [T, Tinv] <;> field_simp [hs] <;> rw [hs_def] <;> ring
  have hdetT : ∀ p q r, det2 (T p) (T q) (T r) = det2 p q r / s := by
    intro p q r; dsimp [det2, T]; field_simp [hs]; rw [hs_def]; ring
  have hd2T : ∀ p q, d2 (T p) (T q) = d2 p q / s := by
    intro p q; dsimp [d2, T]; field_simp [hs]; rw [hs_def]; ring
  have hd2Tinv : ∀ p q, d2 (Tinv p) (Tinv q) = s * d2 p q := by
    intro p q; dsimp [d2, Tinv]; rw [hs_def]; ring
  set b' := T b with hb'_def
  set c' := T c with hc'_def
  set d' := T d with hd'_def
  set f' := T f with hf'_def
  set o₁' := T o₁ with ho₁'_def
  set o₂' := T o₂ with ho₂'_def
  set o₃' := T o₃ with ho₃'_def
  set o₄' := T o₄ with ho₄'_def
  have hb'_im : b'.2 = 0 := by
    have h := hdetT e a b
    rw [hTe, hTa, ← hb'_def, heab, zero_div] at h
    dsimp [det2] at h
    linarith
  have hd'_im : d'.2 ≠ 0 := by
    have h := hdetT e a d
    rw [hTe, hTa, ← hd'_def] at h
    have hne : det2 e a d / s ≠ 0 := div_ne_zero hiEAD hs
    rw [← h] at hne
    dsimp [det2] at hne
    intro hd0; apply hne; rw [hd0]; ring
  set bb : ℝ := b'.1
  set d₁ : ℝ := d'.1
  set d₂ : ℝ := d'.2
  set cc : ℝ := c'.2 / d₂
  have hb'_eq : b' = (bb, 0) := Prod.ext rfl hb'_im
  have hd'_eq : d' = (d₁, d₂) := Prod.ext rfl rfl
  have hc'_eq : c' = (cc * d₁, cc * d₂) := by
    have h := hdetT e c d
    rw [hTe, ← hc'_def, ← hd'_def, hecd, zero_div] at h
    dsimp [det2] at h
    ext
    · dsimp [cc, d₁]
      have hd2' : d'.2 ≠ 0 := hd'_im
      field_simp [hd2']; linarith
    · dsimp [cc]
      exact (div_mul_cancel₀ _ hd'_im).symm
  have hbc_ne : bb * (cc * d₂) ≠ 0 := by
    have h := hdetT e b c
    rw [hTe, ← hb'_def, ← hc'_def, hb'_eq, hc'_eq] at h
    have hne : det2 e b c / s ≠ 0 := div_ne_zero hiEBC hs
    rw [← h] at hne
    dsimp [det2] at hne
    simpa using hne
  have hbb0 : bb ≠ 0 := fun h0 => hbc_ne (by rw [h0]; ring)
  have hcc0 : cc ≠ 0 := fun h0 => hbc_ne (by rw [h0]; ring)
  have hfab_ne : (bb - 1) * f'.2 ≠ 0 := by
    have h := hdetT f a b
    rw [← hf'_def, hTa, ← hb'_def, hb'_eq] at h
    have hne : det2 f a b / s ≠ 0 := div_ne_zero hiFAB hs
    rw [← h] at hne
    dsimp [det2] at hne
    intro hz; apply hne; linarith
  have hbb1 : bb ≠ 1 := fun h1 => hfab_ne (by rw [h1]; ring)
  have hfcd_ne : (cc - 1) * (f'.1 * d₂ - f'.2 * d₁) ≠ 0 := by
    have h := hdetT f c d
    rw [← hf'_def, ← hc'_def, ← hd'_def, hc'_eq, hd'_eq] at h
    have hne : det2 f c d / s ≠ 0 := div_ne_zero hiFCD hs
    rw [← h] at hne
    dsimp [det2] at hne
    intro hz; apply hne; linarith
  have hcc1 : cc ≠ 1 := fun h1 => hfcd_ne (by rw [h1]; ring)
  have heq_ad : (1 - f'.1) * (d₂ - f'.2) - (0 - f'.2) * (d₁ - f'.1) = 0 := by
    have h := hdetT f a d
    rw [← hf'_def, hTa, ← hd'_def, hd'_eq, hfad, zero_div] at h
    simpa [det2] using h
  have heq_bc : (bb - f'.1) * (cc * d₂ - f'.2) - (0 - f'.2) * (cc * d₁ - f'.1) = 0 := by
    have h := hdetT f b c
    rw [← hf'_def, ← hb'_def, ← hc'_def, hb'_eq, hc'_eq, hfbc, zero_div] at h
    simpa [det2] using h
  have hcb_mul : (cc - bb) * f'.2 = cc * (1 - bb) * d₂ :=
    solve_f_eq heq_ad heq_bc
  have hcb : cc - bb ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hcb_mul
    have hne : cc * (1 - bb) * d₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero hcc0 (sub_ne_zero.mpr hbb1.symm)) hd'_im
    exact hne hcb_mul.symm
  have hf'_eq : f' = (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) := by
    have hf2 : f'.2 = cc * (1 - bb) * d₂ / (cc - bb) := by
      field_simp [hcb]; linarith
    have hf1 : f'.1 = 1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb) := by
      have hlin0 : (f'.1 - 1) * d₂ = f'.2 * (d₁ - 1) := by linarith [heq_ad]
      rw [hf2] at hlin0
      have hmul := congrArg (· * (cc - bb)) hlin0
      field_simp [hcb, hd'_im] at hmul ⊢
      linarith
    exact Prod.ext hf1 hf2
  have ho₁' : d2 o₁' (0, 0) = d2 o₁' (1, 0) ∧ d2 o₁' (0, 0) = d2 o₁' (d₁, d₂) := by
    refine ⟨?_, ?_⟩
    · rw [ho₁'_def, ← hTe, ← hTa, hd2T, hd2T, ho₁.1]
    · rw [ho₁'_def, ← hTe, ← hd'_eq, hd'_def, hd2T, hd2T, ho₁.2]
  have ho₂' : d2 o₂' (0, 0) = d2 o₂' (bb, 0) ∧ d2 o₂' (0, 0) = d2 o₂' (cc * d₁, cc * d₂) := by
    refine ⟨?_, ?_⟩
    · rw [ho₂'_def, ← hTe, ← hb'_eq, hb'_def, hd2T, hd2T, ho₂.1]
    · rw [ho₂'_def, ← hTe, ← hc'_eq, hc'_def, hd2T, hd2T, ho₂.2]
  have ho₃' : d2 o₃' (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) = d2 o₃' (1, 0) ∧
              d2 o₃' (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) = d2 o₃' (bb, 0) := by
    refine ⟨?_, ?_⟩
    · rw [ho₃'_def, ← hf'_eq, hf'_def, ← hTa, hd2T, hd2T, ho₃.1]
    · rw [ho₃'_def, ← hf'_eq, hf'_def, ← hb'_eq, hb'_def, hd2T, hd2T, ho₃.2]
  have ho₄' : d2 o₄' (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) = d2 o₄' (cc * d₁, cc * d₂) ∧
              d2 o₄' (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) = d2 o₄' (d₁, d₂) := by
    refine ⟨?_, ?_⟩
    · rw [ho₄'_def, ← hf'_eq, hf'_def, ← hc'_eq, hc'_def, hd2T, hd2T, ho₄.1]
    · rw [ho₄'_def, ← hf'_eq, hf'_def, ← hd'_eq, hd'_def, hd2T, hd2T, ho₄.2]
  obtain ⟨X', Y', Z', h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    normalized_twin_circles bb cc d₁ d₂ hbb0 hbb1 hcc0 hcc1 hd'_im hcb o₁' o₂' o₃' o₄' ho₁' ho₂' ho₃' ho₄'
  refine ⟨Tinv X', Tinv Y', Tinv Z', ?_⟩
  have pull : ∀ p q p' q', d2 p q = d2 p' q' → d2 (Tinv p) (Tinv q) = d2 (Tinv p') (Tinv q') := by
    intro p q p' q' h; rw [hd2Tinv, hd2Tinv, h]
  have hTe_inv : Tinv (0, 0) = e := by rw [← hTe, hTinvT]
  have hTf_inv : Tinv (1 + cc * (1 - bb) * (d₁ - 1) / (cc - bb), cc * (1 - bb) * d₂ / (cc - bb)) = f := by
    rw [← hf'_eq, hf'_def, hTinvT]
  have ho1_inv : Tinv o₁' = o₁ := by rw [ho₁'_def, hTinvT]
  have ho2_inv : Tinv o₂' = o₂ := by rw [ho₂'_def, hTinvT]
  have ho3_inv : Tinv o₃' = o₃ := by rw [ho₃'_def, hTinvT]
  have ho4_inv : Tinv o₄' = o₄ := by rw [ho₄'_def, hTinvT]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [hTe_inv, ho1_inv] using pull _ _ _ _ h1
  · simpa [hTe_inv, ho2_inv] using pull _ _ _ _ h2
  · simpa [hTe_inv, hTf_inv] using pull _ _ _ _ h3
  · simpa [hTe_inv, ho3_inv] using pull _ _ _ _ h4
  · simpa [hTe_inv, ho4_inv] using pull _ _ _ _ h5
  · simpa [hTe_inv, ho1_inv] using pull _ _ _ _ h6
  · simpa [hTe_inv, ho2_inv] using pull _ _ _ _ h7
  · simpa [hTe_inv, ho3_inv] using pull _ _ _ _ h8
  · simpa [hTe_inv, ho4_inv] using pull _ _ _ _ h9

end MO477497Proof

theorem OMA.solution : type_of% @OMA.S_mo_477497.main := by
  intro A B C D E F O₁ O₂ O₃ O₄ hEAB hECD hFAD hFBC hEAD hEBC hFAB hFCD hO₁ hO₂ hO₃ hO₄
  obtain ⟨X, Y, Z, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    MO477497Proof.pair_twin_circles
      (MO477497Proof.toPair A) (MO477497Proof.toPair B) (MO477497Proof.toPair C)
      (MO477497Proof.toPair D) (MO477497Proof.toPair E) (MO477497Proof.toPair F)
      (MO477497Proof.toPair O₁) (MO477497Proof.toPair O₂) (MO477497Proof.toPair O₃)
      (MO477497Proof.toPair O₄)
      (MO477497Proof.det2_eq_zero_of_mem_line hEAB)
      (MO477497Proof.det2_eq_zero_of_mem_line hECD)
      (MO477497Proof.det2_eq_zero_of_mem_line hFAD)
      (MO477497Proof.det2_eq_zero_of_mem_line hFBC)
      (MO477497Proof.det2_ne_zero_of_affineIndependent hEAD)
      (MO477497Proof.det2_ne_zero_of_affineIndependent hEBC)
      (MO477497Proof.det2_ne_zero_of_affineIndependent hFAB)
      (MO477497Proof.det2_ne_zero_of_affineIndependent hFCD)
      ⟨MO477497Proof.d2_eq_of_dist_eq hO₁.1, MO477497Proof.d2_eq_of_dist_eq hO₁.2⟩
      ⟨MO477497Proof.d2_eq_of_dist_eq hO₂.1, MO477497Proof.d2_eq_of_dist_eq hO₂.2⟩
      ⟨MO477497Proof.d2_eq_of_dist_eq hO₃.1, MO477497Proof.d2_eq_of_dist_eq hO₃.2⟩
      ⟨MO477497Proof.d2_eq_of_dist_eq hO₄.1, MO477497Proof.d2_eq_of_dist_eq hO₄.2⟩
  refine ⟨MO477497Proof.ofPair X, MO477497Proof.ofPair Y, MO477497Proof.ofPair Z,
    dist (MO477497Proof.ofPair X) E, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h1)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h2)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h3)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h4)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h5)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h6)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h7)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h8)
  · exact MO477497Proof.dist_eq_of_d2_eq (by simpa [MO477497Proof.toPair_ofPair] using h9)

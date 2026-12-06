(* Laws of the normal form, and Theorem 4.1(4).

   The similarity r ~ s is defined as nf r = nf s. This file proves that it
   meets the specification used in DerivativeFiniteness.v: it is an equivalence
   and a congruence, + is idempotent, commutative and associative, and
   r + ∅ ~ r, ε·r ~ r, ∅·r ~ ∅. Syntactic finiteness of the derivatives follows.

   The lemmas play the role of sim2.v in Coquand & Siles, CPP 2011,
   rocq-community/regexp-Brzozowski, MIT licence; each group names its
   counterpart there. The proofs are different, because our smart constructors
   flatten, sort and deduplicate their arguments again at every use, while
   theirs merge lists that are already sorted. *)
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype ssrnat seq path.

From regexderiv Require Import Alphabet.
From regexderiv Require Import Languages.
From regexderiv Require Import RegexSemantics.
From regexderiv Require Import Nullable.
From regexderiv Require Import Derivatives.
From regexderiv Require Import DerivativeFiniteness.
From regexderiv Require Import Canonicalization.
From regexderiv Require Import CanonicalizationCorrectness.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Module CanonicalizationLaws (X : OSYM).
  Import X.

  Module Export CC := CanonicalizationCorrectness X.

  (* ---------------------------------------------------------------- *)
  (* cmpR is a total order. Coquand-Siles: compare_refl, compare_neg,  *)
  (* compare_trans.                                                    *)
  (* ---------------------------------------------------------------- *)

  Lemma cmpA_refl (a : A) : cmpA a a = Eq.
  Proof.
    have := introT (cmpA_eq_axiom a a) (erefl a).
    by case: (cmpA a a).
  Qed.

  Lemma cmpR_refl (r : regex) : cmpR r r = Eq.
  Proof.
    elim: r => [| |a|r1 IH1 r2 IH2|r1 IH1 r2 IH2|r IH|r1 IH1 r2 IH2|r IH] //=;
      rewrite ?IH1 ?IH2 ?IH //.
    exact: cmpA_refl.
  Qed.

  Lemma cmpR_neg (r s : regex) : cmpR s r = CompOpp (cmpR r s).
  Proof.
    elim: r s => [| |a|r1 IH1 r2 IH2|r1 IH1 r2 IH2|r IH|r1 IH1 r2 IH2|r IH]
                 [| |b|s1 s2|s1 s2|s|s1 s2|s] //=.
    - exact: cmpA_neg.
    - by rewrite (IH1 s1); case: (cmpR r1 s1) => //=.
    - by rewrite (IH1 s1); case: (cmpR r1 s1) => //=.
    - by rewrite (IH1 s1); case: (cmpR r1 s1) => //=.
  Qed.

  (* Transitivity of a lexicographic comparison of two components. *)
  Lemma cmpR_lex_trans (r1 s1 t1 r2 s2 t2 : regex) (x : comparison) :
    (forall y, cmpR r1 s1 = y -> cmpR s1 t1 = y -> cmpR r1 t1 = y) ->
    (forall y, cmpR r2 s2 = y -> cmpR s2 t2 = y -> cmpR r2 t2 = y) ->
    (if cmpR r1 s1 is Eq then cmpR r2 s2 else cmpR r1 s1) = x ->
    (if cmpR s1 t1 is Eq then cmpR s2 t2 else cmpR s1 t1) = x ->
    (if cmpR r1 t1 is Eq then cmpR r2 t2 else cmpR r1 t1) = x.
  Proof.
    move=> H1 H2; case E1: (cmpR r1 s1) => [||].
    - have ? := cmpR_eq E1; subst s1.
      by case: (cmpR r1 t1) => //; exact: H2.
    - move=> <-; case E2: (cmpR s1 t1) => [||] //.
      + by have ? := cmpR_eq E2; subst t1; rewrite E1.
      + by rewrite (H1 _ E1 E2).
    - move=> <-; case E2: (cmpR s1 t1) => [||] //.
      + by have ? := cmpR_eq E2; subst t1; rewrite E1.
      + by rewrite (H1 _ E1 E2).
  Qed.

  Lemma cmpR_trans (r s t : regex) (x : comparison) :
    cmpR r s = x -> cmpR s t = x -> cmpR r t = x.
  Proof.
    elim: r s t x => [| |a|r1 IH1 r2 IH2|r1 IH1 r2 IH2|r IH|r1 IH1 r2 IH2|r IH]
                     [| |b|s1 s2|s1 s2|s|s1 s2|s] [| |c|t1 t2|t1 t2|t|t1 t2|t] x //=;
      try by move=> <-.
    - exact: cmpA_trans.
    - by apply: cmpR_lex_trans; [exact: IH1 | exact: IH2].
    - by apply: cmpR_lex_trans; [exact: IH1 | exact: IH2].
    - exact: IH.
    - by apply: cmpR_lex_trans; [exact: IH1 | exact: IH2].
    - exact: IH.
  Qed.

  (* The strict order that goes with leR. *)
  Definition ltR (r s : regex) : bool :=
    match cmpR r s with Lt => true | _ => false end.

  Lemma leR_total : total leR.
  Proof. by move=> r s; rewrite /leR (cmpR_neg r s); case: (cmpR r s). Qed.

  Lemma ltR_trans : transitive ltR.
  Proof.
    move=> s r t; rewrite /ltR.
    case E1: (cmpR r s) => // _; case E2: (cmpR s t) => // _.
    by rewrite (cmpR_trans E1 E2).
  Qed.

  Lemma ltR_irr : irreflexive ltR.
  Proof. by move=> r; rewrite /ltR cmpR_refl. Qed.

  Lemma leR_ltR (r s : regex) : leR r s -> ~~ eqR r s -> ltR r s.
  Proof. by rewrite /leR /eqR /ltR; case: (cmpR r s). Qed.

  (* ---------------------------------------------------------------- *)
  (* Sorting and removing duplicates give a list that depends only on  *)
  (* the set of elements. Coquand-Siles use mathcomp's sort and undup  *)
  (* directly; here sortR and dedup_adj are linked to mathcomp's       *)
  (* sorted, and uniqueness is mathcomp's irr_sorted_eq.               *)
  (* ---------------------------------------------------------------- *)

  Lemma path_insertR (x r : regex) (xs : seq regex) :
    leR x r -> path leR x xs -> path leR x (insertR r xs).
  Proof.
    elim: xs x => [|y ys IH] x Hxr /=; first by rewrite Hxr.
    case/andP=> Hxy Hys; case: ifP => Hry /=.
    - by rewrite Hxr Hry Hys.
    - rewrite Hxy /=; apply: IH => //.
      by move: (leR_total r y); rewrite Hry.
  Qed.

  Lemma insertR_sorted (x : regex) (xs : seq regex) :
    sorted leR xs -> sorted leR (insertR x xs).
  Proof.
    case: xs => [|y ys] //= Hys; case: ifP => Hxy /=; first by rewrite Hxy.
    apply: path_insertR => //.
    by move: (leR_total x y); rewrite Hxy.
  Qed.

  Lemma sortR_sorted (xs : seq regex) : sorted leR (sortR xs).
  Proof. by elim: xs => [|x xs IH] //=; exact: insertR_sorted. Qed.

  Lemma mem_sortR (xs : seq regex) : sortR xs =i xs.
  Proof. by move=> y; rewrite -!has_pred1 has_sortR. Qed.

  Lemma mem_dedup_adj (xs : seq regex) : dedup_adj xs =i xs.
  Proof.
    move=> y; rewrite -!has_pred1; apply: has_dedup_adj.
    by move=> u v /eqR_sound ->.
  Qed.

  Lemma dedup_adj_cons2 (x y : regex) (zs : seq regex) :
    dedup_adj (x :: y :: zs) =
    if eqR x y then dedup_adj (y :: zs) else x :: dedup_adj (y :: zs).
  Proof. by []. Qed.

  (* On a sorted list, dedup_adj keeps the head and gives a strictly sorted
     list. *)
  Lemma dedup_adj_path (x : regex) (xs : seq regex) :
    path leR x xs ->
    exists2 ys, dedup_adj (x :: xs) = x :: ys & path ltR x ys.
  Proof.
    elim: xs x => [|y zs IH] x; first by exists [::].
    rewrite [path leR x (y :: zs)]/=.
    case/andP=> Hxy /IH [ys Eys Hys].
    rewrite dedup_adj_cons2; case E: (eqR x y).
    - by rewrite (eqR_sound E); exists ys.
    - exists (y :: ys); first by rewrite Eys.
      by rewrite /= Hys andbT; apply: leR_ltR => //; rewrite E.
  Qed.

  Lemma dedup_adj_sorted (xs : seq regex) :
    sorted leR xs -> sorted ltR (dedup_adj xs).
  Proof.
    case: xs => [|x xs] // /dedup_adj_path [ys -> Hys].
    exact: Hys.
  Qed.

  Lemma dedup_sortR_eq (xs ys : seq regex) :
    xs =i ys -> dedup_adj (sortR xs) = dedup_adj (sortR ys).
  Proof.
    move=> H; apply: (irr_sorted_eq ltR_trans ltR_irr).
    - exact: dedup_adj_sorted (sortR_sorted xs).
    - exact: dedup_adj_sorted (sortR_sorted ys).
    - by move=> z; rewrite !mem_dedup_adj !mem_sortR.
  Qed.

  Lemma dedup_sortR_id (xs : seq regex) :
    sorted ltR xs -> dedup_adj (sortR xs) = xs.
  Proof.
    move=> H; apply: (irr_sorted_eq ltR_trans ltR_irr) => //.
    - exact: dedup_adj_sorted (sortR_sorted xs).
    - by move=> z; rewrite mem_dedup_adj mem_sortR.
  Qed.

  Lemma all_dedup_sortR (P : pred regex) (xs : seq regex) :
    all P (dedup_adj (sortR xs)) = all P xs.
  Proof.
    rewrite all_dedup_adj; first exact: all_sortR.
    by move=> x y /eqR_sound ->.
  Qed.

  Lemma all_filter_sub (T : Type) (P a : pred T) (s : seq T) :
    all P s -> all P (filter a s).
  Proof.
    elim: s => [|x s IH] //= /andP [Px /IH Hs].
    by case: (a x) => //=; rewrite Px.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* similar is an equivalence and a congruence.                       *)
  (* Coquand-Siles: ssim2_Eq, ssim2_congr_Plus, ssim2_congr_Conc,      *)
  (* ssim2_congr_And, ssim2_congr_Star, ssim2_congr_Not.               *)
  (* ---------------------------------------------------------------- *)

  Lemma similar_refl (r : regex) : similar r r.
  Proof. exact/similar_iff_nf_eq. Qed.

  Lemma similar_sym (r s : regex) : similar r s -> similar s r.
  Proof. by move=> /similar_iff_nf_eq H; apply/similar_iff_nf_eq. Qed.

  Lemma similar_trans (r s t : regex) :
    similar r s -> similar s t -> similar r t.
  Proof.
    move=> /similar_iff_nf_eq H1 /similar_iff_nf_eq H2.
    by apply/similar_iff_nf_eq; rewrite H1.
  Qed.

  Lemma similar_Alt (r r' s s' : regex) :
    similar r r' -> similar s s' -> similar (Alt r s) (Alt r' s').
  Proof.
    move=> /similar_iff_nf_eq H1 /similar_iff_nf_eq H2; apply/similar_iff_nf_eq.
    by move: H1 H2; rewrite /nf /= => -> ->.
  Qed.

  Lemma similar_Seq (r r' s s' : regex) :
    similar r r' -> similar s s' -> similar (Seq r s) (Seq r' s').
  Proof.
    move=> /similar_iff_nf_eq H1 /similar_iff_nf_eq H2; apply/similar_iff_nf_eq.
    by move: H1 H2; rewrite /nf /= => -> ->.
  Qed.

  Lemma similar_And (r r' s s' : regex) :
    similar r r' -> similar s s' -> similar (And r s) (And r' s').
  Proof.
    move=> /similar_iff_nf_eq H1 /similar_iff_nf_eq H2; apply/similar_iff_nf_eq.
    by move: H1 H2; rewrite /nf /= => -> ->.
  Qed.

  Lemma similar_Star (r r' : regex) : similar r r' -> similar (Star r) (Star r').
  Proof.
    move=> /similar_iff_nf_eq H; apply/similar_iff_nf_eq.
    by move: H; rewrite /nf /= => ->.
  Qed.

  Lemma similar_Neg (r r' : regex) : similar r r' -> similar (Neg r) (Neg r').
  Proof.
    move=> /similar_iff_nf_eq H; apply/similar_iff_nf_eq.
    by move: H; rewrite /nf /= => ->.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* + is commutative and associative. These hold for all arguments.   *)
  (* Coquand-Siles: mkPlusC, mkPlusA.                                  *)
  (* ---------------------------------------------------------------- *)

  Definition isAlt (r : regex) : bool :=
    match r with Alt _ _ => true | _ => false end.

  (* The summands of r: the terms of its sum, without ∅. *)
  Definition summands (r : regex) : seq regex :=
    filter (fun t => ~~ isEmpty t) (plus_terms r).

  Lemma mkPlusE (r s : regex) :
    mkPlus r s = mkPlus_list (dedup_adj (sortR (summands r ++ summands s))).
  Proof. by rewrite /mkPlus /summands -filter_cat. Qed.

  Lemma plus_terms_nonAlt (r : regex) : all (fun t => ~~ isAlt t) (plus_terms r).
  Proof. by elim: r => //= r1 IH1 r2 IH2; rewrite all_cat IH1 IH2. Qed.

  Lemma plus_terms_id (r : regex) : ~~ isAlt r -> plus_terms r = [:: r].
  Proof. by case: r. Qed.

  Lemma plus_terms_nonnil (r : regex) : plus_terms r != [::].
  Proof. by elim: r => //= r1 IH1 r2 _; case: (plus_terms r1) IH1. Qed.

  Lemma mkPlus_list_cons2 (x y : regex) (zs : seq regex) :
    mkPlus_list (x :: y :: zs) = Alt x (mkPlus_list (y :: zs)).
  Proof. by []. Qed.

  Lemma plus_terms_mkPlus_list (xs : seq regex) :
    all (fun t => ~~ isAlt t) xs -> xs != [::] ->
    plus_terms (mkPlus_list xs) = xs.
  Proof.
    elim: xs => [//|x xs IH] /andP [Hx Hxs] _.
    case: xs IH Hxs => [|y zs] IH Hxs; first exact: plus_terms_id.
    rewrite mkPlus_list_cons2.
    change (plus_terms x ++ plus_terms (mkPlus_list (y :: zs)) = x :: y :: zs).
    by rewrite (plus_terms_id Hx) IH.
  Qed.

  Lemma summands_nonAlt (r : regex) : all (fun t => ~~ isAlt t) (summands r).
  Proof. exact: all_filter_sub (plus_terms_nonAlt r). Qed.

  Lemma summands_nonEmpty (r : regex) : all (fun t => ~~ isEmpty t) (summands r).
  Proof. exact: filter_all. Qed.

  Lemma summands_mkPlus_list (xs : seq regex) :
    all (fun t => ~~ isAlt t) xs -> all (fun t => ~~ isEmpty t) xs ->
    summands (mkPlus_list xs) = xs.
  Proof.
    case: xs => [|x xs] // HA HE.
    by rewrite /summands plus_terms_mkPlus_list //; apply/all_filterP.
  Qed.

  (* The summands of a normalized sum are those of its two arguments. *)
  Lemma summands_mkPlus (r s : regex) :
    summands (mkPlus r s) =i summands r ++ summands s.
  Proof.
    move=> z; rewrite mkPlusE summands_mkPlus_list.
    - by rewrite mem_dedup_adj mem_sortR.
    - by rewrite all_dedup_sortR all_cat !summands_nonAlt.
    - by rewrite all_dedup_sortR all_cat !summands_nonEmpty.
  Qed.

  Lemma mkPlusC (r s : regex) : mkPlus r s = mkPlus s r.
  Proof.
    rewrite !mkPlusE; congr mkPlus_list; apply: dedup_sortR_eq => z.
    by rewrite !mem_cat orbC.
  Qed.

  Lemma mkPlusA (r s t : regex) : mkPlus (mkPlus r s) t = mkPlus r (mkPlus s t).
  Proof.
    rewrite (mkPlusE (mkPlus r s) t) (mkPlusE r (mkPlus s t)).
    congr mkPlus_list; apply: dedup_sortR_eq => z.
    by rewrite !mem_cat !summands_mkPlus !mem_cat orbA.
  Qed.

  Lemma similar_AltC (r s : regex) : similar (Alt r s) (Alt s r).
  Proof. apply/similar_iff_nf_eq; exact: mkPlusC. Qed.

  Lemma similar_AltA (r s t : regex) :
    similar (Alt (Alt r s) t) (Alt r (Alt s t)).
  Proof. apply/similar_iff_nf_eq; exact: mkPlusA. Qed.

  (* ---------------------------------------------------------------- *)
  (* Normal forms are well-formed. Coquand-Siles: wf_re, wf_re_can.    *)
  (* ---------------------------------------------------------------- *)

  Definition isSeq (r : regex) : bool :=
    match r with Seq _ _ => true | _ => false end.

  (* The shape of a normal form, as far as the laws below need it:
     - a sum is right-nested, its terms are strictly increasing, and none of
       them is a sum or ∅;
     - a product is right-nested, and none of its factors is a product, ε or ∅.
     Nothing is required of *, & and ¬ beyond their subterms. *)
  Fixpoint wf (r : regex) : bool :=
    match r with
    | Alt a b => [&& ~~ isAlt a, ~~ isEmpty a, ~~ isEmpty b, wf a, wf b
                   & ltR a (head Empty (plus_terms b))]
    | Seq a b => [&& ~~ isSeq a, ~~ isEps a, ~~ isEmpty a, ~~ isEps b,
                     ~~ isEmpty b, wf a & wf b]
    | Star a => wf a
    | And a b => wf a && wf b
    | Neg a => wf a
    | _ => true
    end.

  Lemma wf_Alt (a b : regex) :
    wf (Alt a b) = [&& ~~ isAlt a, ~~ isEmpty a, ~~ isEmpty b, wf a, wf b
                      & ltR a (head Empty (plus_terms b))].
  Proof. by []. Qed.

  Lemma wf_Seq (a b : regex) :
    wf (Seq a b) = [&& ~~ isSeq a, ~~ isEps a, ~~ isEmpty a, ~~ isEps b,
                       ~~ isEmpty b, wf a & wf b].
  Proof. by []. Qed.

  (* The terms of a well-formed sum, product or intersection are well-formed. *)
  Lemma wf_plus_terms (r : regex) : wf r -> all wf (plus_terms r).
  Proof.
    elim: r => [| |c|a IHa b IHb|a _ b _|a _|a _ b _|a _] //=;
      try by rewrite andbT.
    case/and5P=> _ _ _ Ha /andP [Hb _].
    by rewrite all_cat IHa ?IHb.
  Qed.

  Lemma wf_conc_terms (r : regex) : wf r -> all wf (conc_terms r).
  Proof.
    elim: r => [| |c|a _ b _|a IHa b IHb|a _|a _ b _|a _] //=;
      try by rewrite andbT.
    case/and5P=> _ _ _ _ /and3P [_ Ha Hb].
    by rewrite all_cat IHa ?IHb.
  Qed.

  Lemma wf_and_terms (r : regex) : wf r -> all wf (and_terms r).
  Proof.
    elim: r => [| |c|a _ b _|a _ b _|a _|a IHa b IHb|a _] //=;
      try by rewrite andbT.
    case/andP=> Ha Hb.
    by rewrite all_cat IHa ?IHb.
  Qed.

  (* A strictly increasing list of well-formed terms, none of them a sum or ∅,
     rebuilds into a well-formed sum. *)
  Lemma mkPlus_list_nonEmpty (x : regex) (xs : seq regex) :
    ~~ isEmpty x -> ~~ isEmpty (mkPlus_list (x :: xs)).
  Proof. by case: xs. Qed.

  Lemma wf_mkPlus_list (xs : seq regex) :
    all wf xs -> all (fun t => ~~ isAlt t) xs ->
    all (fun t => ~~ isEmpty t) xs -> sorted ltR xs -> wf (mkPlus_list xs).
  Proof.
    elim: xs => [//|x xs IH] /andP [Wx Wxs] /andP [Ax Axs] /andP [Ex Exs].
    case: xs IH Wxs Axs Exs => [|y zs] IH Wxs Axs Exs; first by [].
    rewrite [sorted ltR _]/= => /andP [Hxy Hs].
    have /andP [Ey _] := Exs.
    rewrite mkPlus_list_cons2 wf_Alt; apply/and5P; split=> //.
    - exact: mkPlus_list_nonEmpty.
    - by rewrite IH // plus_terms_mkPlus_list.
  Qed.

  Lemma conc_terms_nonSeq (r : regex) : all (fun t => ~~ isSeq t) (conc_terms r).
  Proof. by elim: r => //= r1 IH1 r2 IH2; rewrite all_cat IH1 IH2. Qed.

  Lemma conc_terms_id (r : regex) : ~~ isSeq r -> conc_terms r = [:: r].
  Proof. by case: r. Qed.

  Lemma conc_terms_nonnil (r : regex) : conc_terms r != [::].
  Proof. by elim: r => //= r1 IH1 r2 _; case: (conc_terms r1) IH1. Qed.

  Lemma mkConc_list_cons2 (x y : regex) (zs : seq regex) :
    mkConc_list (x :: y :: zs) = Seq x (mkConc_list (y :: zs)).
  Proof. by []. Qed.

  Lemma mkConc_list_nonunit (x : regex) (xs : seq regex) :
    ~~ isEps x -> ~~ isEmpty x ->
    ~~ isEps (mkConc_list (x :: xs)) && ~~ isEmpty (mkConc_list (x :: xs)).
  Proof. by case: xs => [|y ys] /= Px Ex; rewrite ?Px ?Ex. Qed.

  Lemma wf_mkConc_list (zs : seq regex) :
    all wf zs -> all (fun t => ~~ isSeq t) zs -> all (fun t => ~~ isEps t) zs ->
    all (fun t => ~~ isEmpty t) zs -> wf (mkConc_list zs).
  Proof.
    elim: zs => [//|x xs IH] /andP [Wx Wxs] /andP [Sx Sxs] /andP [Px Pxs]
                             /andP [Ex Exs].
    case: xs IH Wxs Sxs Pxs Exs => [|y zs] IH Wxs Sxs Pxs Exs; first by [].
    have /andP [Py _] := Pxs; have /andP [Ey _] := Exs.
    have /andP [H1 H2] := mkConc_list_nonunit zs Py Ey.
    rewrite mkConc_list_cons2 wf_Seq; apply/and5P; split=> //.
    by rewrite H2 Wx IH.
  Qed.

  Lemma wf_mkAnd_list (ws : seq regex) : all wf ws -> wf (mkAnd_list ws).
  Proof.
    elim: ws => [//|x xs IH] /andP [Wx Wxs].
    case: xs IH Wxs => [|y zs] IH Wxs; first by [].
    by change (wf x && wf (mkAnd_list (y :: zs))); rewrite Wx IH.
  Qed.

  (* Each smart constructor preserves well-formedness. *)
  Lemma wf_mkPlus (r s : regex) : wf r -> wf s -> wf (mkPlus r s).
  Proof.
    move=> Wr Ws; rewrite mkPlusE; apply: wf_mkPlus_list.
    - rewrite all_dedup_sortR all_cat /summands.
      by apply/andP; split; apply: all_filter_sub; exact: wf_plus_terms.
    - by rewrite all_dedup_sortR all_cat !summands_nonAlt.
    - by rewrite all_dedup_sortR all_cat !summands_nonEmpty.
    - exact: dedup_adj_sorted (sortR_sorted _).
  Qed.

  Lemma wf_mkConc (r s : regex) : wf r -> wf s -> wf (mkConc r s).
  Proof.
    move=> Wr Ws; rewrite /mkConc; cbv zeta.
    case: ifP => // /negbT; rewrite -all_predC => HE.
    apply: wf_mkConc_list.
    - by apply: all_filter_sub; rewrite all_cat !wf_conc_terms.
    - by apply: all_filter_sub; rewrite all_cat !conc_terms_nonSeq.
    - exact: filter_all.
    - by apply: all_filter_sub.
  Qed.

  Lemma wf_mkStar (r : regex) : wf r -> wf (mkStar r).
  Proof. by case: r. Qed.

  Lemma wf_mkAnd (r s : regex) : wf r -> wf s -> wf (mkAnd r s).
  Proof.
    move=> Wr Ws; rewrite /mkAnd; cbv zeta.
    case: ifP => // _; apply: wf_mkAnd_list.
    rewrite all_dedup_sortR; apply: all_filter_sub.
    by rewrite all_cat !wf_and_terms.
  Qed.

  Lemma wf_mkNot (r : regex) : wf r -> wf (mkNot r).
  Proof. by case: r. Qed.

  Theorem wf_nf (r : regex) : wf (nf r).
  Proof.
    rewrite /nf.
    elim: r => [| |a|r1 IH1 r2 IH2|r1 IH1 r2 IH2|r IH|r1 IH1 r2 IH2|r IH] //.
    - exact: wf_mkPlus.
    - exact: wf_mkConc.
    - exact: wf_mkStar.
    - exact: wf_mkAnd.
    - exact: wf_mkNot.
  Qed.

  (* ---------------------------------------------------------------- *)
  (* A well-formed expression is a fixed point of the constructors.    *)
  (* Coquand-Siles: mkPlus_id, mkPlus_CVoid_rt, mkConc_CEps_lt,        *)
  (* mkConc_CVoid_lt.                                                  *)
  (* ---------------------------------------------------------------- *)

  Lemma wf_plus_shape (n : regex) : wf n ->
    [/\ mkPlus_list (plus_terms n) = n, sorted ltR (plus_terms n)
      & ~~ isEmpty n -> all (fun t => ~~ isEmpty t) (plus_terms n)].
  Proof.
    elim: n => [| |c|a _ b IHb|a _ b _|a _|a _ b _|a _];
      try by move=> _; split=> //=; rewrite ?andbT.
    rewrite wf_Alt => /and5P [Aa Ea Eb Wa /andP [Wb Hab]].
    have [Eq Hs HE] := IHb Wb.
    rewrite [plus_terms _]/= (plus_terms_id Aa) cat1s.
    case E: (plus_terms b) Eq Hs HE Hab (plus_terms_nonnil b)
      => [|y ys] // Eq Hs HE Hab _.
    split.
    - by rewrite mkPlus_list_cons2 Eq.
    - by apply/andP; split.
    - by move=> _; apply/andP; split=> //; exact: HE.
  Qed.

  Lemma wf_conc_shape (n : regex) : wf n ->
    [/\ mkConc_list (conc_terms n) = n,
        ~~ isEmpty n -> all (fun t => ~~ isEmpty t) (conc_terms n)
      & ~~ isEps n -> all (fun t => ~~ isEps t) (conc_terms n)].
  Proof.
    elim: n => [| |c|a _ b _|a _ b IHb|a _|a _ b _|a _];
      try by move=> _; split=> //=; rewrite ?andbT.
    rewrite wf_Seq => /and5P [Sa Pa Ea Pb /and3P [Eb Wa Wb]].
    have [Eq HE HP] := IHb Wb.
    rewrite [conc_terms _]/= (conc_terms_id Sa) cat1s.
    case E: (conc_terms b) Eq HE HP (conc_terms_nonnil b)
      => [|y ys] // Eq HE HP _.
    split.
    - by rewrite mkConc_list_cons2 Eq.
    - by move=> _; apply/andP; split=> //; exact: HE.
    - by move=> _; apply/andP; split=> //; exact: HP.
  Qed.

  Lemma mkPlus_Empty (n : regex) : wf n -> mkPlus n Empty = n.
  Proof.
    move=> W; have [Eq Hs HE] := wf_plus_shape W.
    case En: (isEmpty n); first by clear W Eq Hs HE; case: n En.
    rewrite mkPlusE; have -> : summands Empty = [::] by [].
    rewrite cats0 /summands; move/all_filterP: (HE (negbT En)) => ->.
    by rewrite dedup_sortR_id.
  Qed.

  Lemma mkPlus_id (n : regex) : wf n -> mkPlus n n = n.
  Proof.
    move=> W; transitivity (mkPlus n Empty); last exact: mkPlus_Empty.
    rewrite !mkPlusE; have -> : summands Empty = [::] by [].
    congr mkPlus_list; apply: dedup_sortR_eq => z.
    by rewrite cats0 mem_cat orbb.
  Qed.

  Lemma mkConc_Eps (n : regex) : wf n -> mkConc Eps n = n.
  Proof.
    move=> W; have [Eq HE HP] := wf_conc_shape W.
    case En: (isEmpty n); first by clear W Eq HE HP; case: n En.
    case Pn: (isEps n); first by clear W Eq HE HP En; case: n Pn.
    have H0 : has isEmpty (conc_terms n) = false.
    { by apply/negbTE; rewrite -all_predC; exact: HE (negbT En). }
    rewrite /mkConc; cbv zeta.
    have -> : conc_terms Eps ++ conc_terms n = Eps :: conc_terms n by [].
    rewrite /= H0; move/all_filterP: (HP (negbT Pn)) => ->.
    exact: Eq.
  Qed.

  Lemma similar_AltI (r : regex) : similar (Alt r r) r.
  Proof. apply/similar_iff_nf_eq; exact: mkPlus_id (wf_nf r). Qed.

  Lemma similar_Alt0 (r : regex) : similar (Alt r Empty) r.
  Proof. apply/similar_iff_nf_eq; exact: mkPlus_Empty (wf_nf r). Qed.

  Lemma similar_Seq1 (r : regex) : similar (Seq Eps r) r.
  Proof. apply/similar_iff_nf_eq; exact: mkConc_Eps (wf_nf r). Qed.

  Lemma similar_Seq0 (r : regex) : similar (Seq Empty r) Empty.
  Proof. exact/similar_iff_nf_eq. Qed.

  (* ---------------------------------------------------------------- *)
  (* Theorem 4.1(4): syntactic finiteness.                             *)
  (* Coquand-Siles: sim2_finite_number_of_der.                         *)
  (* ---------------------------------------------------------------- *)

  (* Every normal form of a derivative of r is in this list. *)
  Definition D_candidates (r : regex) : seq regex := [seq nf x | x <- D_reprs r].

  Lemma D_candidates_complete (r : regex) (u : word) :
    List.In (nf (D u r)) (D_candidates r).
  Proof.
    have [x Hx /similar_iff_nf_eq ->] :
      exists2 x, x \in D_reprs r & similar (D u r) x.
    { apply: (@D_reprs_complete (fun s t => similar s t)).
      - exact: similar_refl.
      - exact: similar_sym.
      - exact: similar_trans.
      - exact: similar_AltI.
      - exact: similar_AltC.
      - exact: similar_AltA.
      - exact: similar_Alt0.
      - exact: similar_Seq1.
      - exact: similar_Seq0.
      - exact: similar_Alt.
      - by move=> s s' t Hs; apply: similar_Seq => //; exact: similar_refl.
      - exact: similar_And.
      - exact: similar_Neg. }
    exact: In_map_mem.
  Qed.

  (* Theorem 4.1(4): the derivatives of r have finitely many normal forms. *)
  Theorem D_finite (r : regex) :
    exists l : seq regex, forall u : word, List.In (nf (D u r)) l.
  Proof. by exists (D_candidates r) => u; exact: D_candidates_complete. Qed.

End CanonicalizationLaws.

# Four rays for triangular Diophantine pairs

Write $T_a=a(a+1)/2$. For which integer shifts $n$ can

$$T_a T_b+n=s^2,\qquad a,b,s>0$$

hold? The indices are natural numbers and **may coincide**. For a large
family of positive shifts there is an exact answer in a sharp range. A
different theorem gives an exact answer to the modular question for *every*
integer shift.

## The four rays

Let $p\ge5$ be prime, let $u$ be odd and positive, and assume every prime
dividing $u$ is $1$ or $7$ modulo eight. This includes $u=1$. Put
$n=2(pu)^2$. Existence forces $4u^2\ge17p+33$, with no upper restriction.

In the strip **$4u^2<79p+801$** a pair exists if and only if one of these
four equalities holds. The middle column gives a witness, not just a
necessary congruence.

| $4u^2$ | $(a,b,s)$ | Example $(p,u)$ |
|---|---|---|
| $17p+33$ | $(p-1,2p,p(p+4))$ | $(563,49)$ |
| $31p+129$ | $(p,2p-1,p(p+8))$ | $(12637,313)$ |
| $41p+201$ | $(p-1,2p,p(p+10))$ | $(15683,401)$ |
| $49p+57$ | $(p,7p,p(7p+11)/2)$ | $(1531,137)$ |

At equality in the upper cutoff, $(p,u)=(76717,1231)$ satisfies none of
the four laws, yet $(76717,153433,5887032429)$ is a witness. The theorem
does not classify the exterior.

**Proof idea.** Reflect a minimal pair by replacing $2b+1$ with
$|(2a+1)(2b+1)-8s|$. Descent gives a bounded triple. The quadratic
character of 2 and a test modulo 16 force $p$ to divide a neighbour of
each index. Writing the three odd coordinates as $2px\pm1$, $2py\pm1$,
$2pz\pm1$ turns the cutoff into a finite signed table. Lean checks the
table and the exclusions, and substitution supplies the converses.
The proof also gives unique binary addresses for the sorted pairs and
the gap after the three initial pairs on each ray.

## Local versus integral

A local solution means that **for each** $m>0$ and each height $H$ there
are $H<a<b$ and $s>H$ with $T_aT_b+n\equiv s^2\pmod m$. The representatives
can depend on both $m$ and $H$. This holds exactly when $n$ avoids $2,5$
modulo nine. Bagchi and Zhou-Zheng prove the obstruction modulo nine
(Theorem 11) and solvability modulo every `m` with `9 ∤ m` (Theorem 13);
the criterion here also covers all multiples of nine, every integer shift,
and distinct, arbitrarily large representatives. Away from three, a rational
section suffices; at three, a separate lift works at every power. The proof combines the representatives
and then raises them above the prescribed height.

For each admissible fixed $u$, infinitely many primes with Jacobi symbol
$(2/p)=-1$ give shifts $2(pu)^2\equiv8\pmod9$ passing every local test but
having no integral pair. For instance $242=2\cdot11^2$ passes them all.

## Checking the statements

[Challenge.lean](Challenge.lean) imports only Mathlib. It contains the four
intentional theorem holes. [Solution.lean](Solution.lean) is independent of
the challenge and proves all four targets in namespace `TriangularPairs`:

- `four_ray_classification`: the strict-strip equivalence;
- `sharp_obstruction`: the unconditional-in-height lower bound;
- `local_iff`: the exact modular criterion;
- `local_global_gap`: infinitely many failures for each fixed cofactor.

Two supplements import the solution, never the challenge.
[Signed.lean](Signed.lean) proves a decision procedure for
all signed shifts, explaining how to handle a zero root inside descent.
[Boundary.lean](Boundary.lean) gives a second proof of the
minimum height on the first ray. The audit includes both supplements;
they are not additional Comparator targets.

With Lean 4.36.0, the committed manifest and Python 3, run:

```sh
export LEAN_NUM_THREADS=1
lake exe cache get
lake --wfail build
lake env lean -j1 -DwarningAsError=true scripts/Audit.lean
# One process per module.
for m in Solution Signed Boundary; do
  lake env leanchecker -v "$m" || exit 1
done
scripts/verify-comparator.sh
```

The last command checks the same four statements using Lean, con-ron in
verified mode, and NanoDa, with one worker each. The script only changes
the worker count in Lake's temporary NanoDa configuration. The public
[configuration](comparator.json) permits just
`propext`, `Quot.sound`, and `Classical.choice`.

## Provenance and scope

No systematic literature search beyond the sources below was made, so no
novelty is claimed for the individual results.

- [Bagchi and Zhou-Zheng, §3](https://arxiv.org/abs/2608.27697), Conjecture 12.
- [Bliznac Trebješanin, Proposition 7 and Theorem 9](https://arxiv.org/abs/2603.29565v3),
  for prior descent and prime-support arguments.
- [Ali Romman, Zenodo 25175249](https://doi.org/10.5281/zenodo.25175249),
  26 November 2026, already proves the infinitude in Conjecture 12 using
  shifts twice a power of seven. Equal indices cannot change that family:
  a difference of two squares is never 2 modulo 4. **No priority claim**
  is made for the original conjecture.
- [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/280e5a84ca27025aa43f8cc96d3ff972b7f4a3d6/FormalConjectures/Arxiv/2608.27697/DiophantineTriangularNumbers.lean)
  supplies the predicate and the associated triangular-number convention.

[Source metadata](formalization.yaml) · [Apache-2.0](LICENSE)

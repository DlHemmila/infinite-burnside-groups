# Infinite free Burnside groups: odd exponents from 97, even exponents from 382

Take the free group on $m$ generators and set the $n$-th power of **every** element equal to 1. The result is the free Burnside group $B(m,n)$. In 1902 Burnside asked whether such a group is always finite. This repository contains a complete proof in Lean 4 that it is infinite in the following cases.

> **Theorem.** Let $m \ge 2$. The group $B(m,n)$ is infinite
>
> * for all **odd** $n \ge 97$,
> * for all **even** $n \ge 382$.

So it is infinite for every $n \ge 381$. The theorems also cover some smaller even exponents, among them all multiples of 8 from 312 on. From 306 on, the only even numbers they do not cover are $308, 316, 324, 332, 340, 348, 356, 364, 372$ and $380$.

As of 1 January 2027 we do not know of an earlier proof for these ranges. Adian announced the odd exponents from 101 in 2015, with an outline of the argument. The even part does not rest on odd divisors alone: it includes powers of two, beginning with $512$.

Each statement has no hypotheses besides the ones written here. All proofs are checked by Lean's kernel. They use Lean's three standard axioms and Mathlib.

## What to read first

[`Burnside381/Statement.lean`](Burnside381/Statement.lean) says what is proved. It is one page, imports only Mathlib and uses nothing from the proof:

```lean
abbrev FreeBurnside (α : Type) (n : ℕ) : Type :=
  FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

def OddFrom97 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 97 ≤ n → Odd n → Infinite (FreeBurnside (Fin m) n)

def EvenFrom382 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 382 ≤ n → Even n → Infinite (FreeBurnside (Fin m) n)
```

[`Burnside381/Check.lean`](Burnside381/Check.lean) proves these statements and prints the axioms. [`Burnside381/Expanded.lean`](Burnside381/Expanded.lean) repeats the main theorems with terms of Mathlib only. `Check.lean` also derives the theorem of Novikov and Adian with Adian's bound, all odd $n \ge 665$, in the form in which it is posed as a [formalization problem](https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/).

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Git, about 10 GB of disk space and 8 GB of memory.

```sh
bash check.sh
```

Start from a fresh clone. The script downloads the compiled Mathlib, builds the project, compares the axioms of the main theorems with the expected list, searches the source for gaps, and sends every module under `Burnside381/` through Lean's kernel a second time. The same script runs on GitHub for every push to `main` and every pull request.

You do not have to trust the authors or the comments in the files. You do rely on the page with the statement, on the definitions of free groups and quotients in Mathlib, and on the Lean toolchain: its kernel, and the compiled Mathlib that the script downloads.

## How the proof works

The [proof guide](PROOF.md) explains the ideas on a few pages. The details are in

* [docs/odd.md](docs/odd.md): odd exponents from 97,
* [docs/long-runs.md](docs/long-runs.md): one long case of that proof,
* [docs/even.md](docs/even.md): a guide to the Lean proof for multiples of 8 from 312, and the step to all even exponents from 382.

All of these texts are also in one file, [docs/infinite-burnside-groups.pdf](docs/infinite-burnside-groups.pdf) (62 pages).

| Folder | Content |
| --- | --- |
| `Burnside381/Odd` | odd exponents from 97, 291 files, no Mathlib |
| `Burnside381/Even` | multiples of 8 from 312, 116 files |
| `Burnside381/Join.lean`, `Main.lean` | both parts together: odd from 97, even from 382 |

## Status

The mathematics and the Lean code were written by AI systems, Claude (Anthropic) and Codex (OpenAI), under human direction. **No expert outside this project has read the proof so far.** The Lean files are the proof. The texts in `docs` explain it, and if a text and a Lean file differ, the Lean file counts. The kernel check guarantees that the statements follow from the axioms. It does not say how the proof relates to earlier work, and it does not replace a reader. Comments, questions and corrections are welcome as issues.

## Earlier and related work

That $B(m,n)$ is infinite for large odd $n$ is a theorem of Novikov and Adian (1968, for odd $n \ge 4381$). Adian later lowered the bound to 665. Ivanov and Lysenok proved independently that the groups are infinite for all sufficiently large exponents, powers of two included. Their full proofs appeared in 1994 and 1996, and Lysenok obtained all $n \ge 8000$. [REFERENCES.md](REFERENCES.md) lists the sources we use and other recent results, several of them with Lean proofs.

## License

[Apache 2.0](LICENSE), the license of Lean and Mathlib.

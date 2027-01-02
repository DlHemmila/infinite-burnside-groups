# Infinite free Burnside groups: odd exponents from 93, even exponents from 366

Take the free group on $m$ generators and set the $n$-th power of **every** element equal to 1. The result is the free Burnside group $B(m,n)$. In 1902 Burnside asked whether such a group is always finite. This repository contains a complete proof in Lean 4 that it is infinite in the following cases.

> **Theorem.** Let $m \ge 2$. The group $B(m,n)$ is infinite
>
> * for all **odd** $n \ge 93$,
> * for all **even** $n \ge 366$.

So it is infinite for every $n \ge 365$. The theorems also cover some smaller even exponents, among them all multiples of 8 from 240 on. From 234 on, the only even numbers they do not cover are $236, 244, 252, \dots, 356$ and $364$, the seventeen numbers from 234 through 364 that leave the remainder 4 when divided by 8.

As of 1 January 2027 we do not know of an earlier proof for these ranges. Adian announced the odd exponents from 101 in 2015, with an outline of the argument. The even part does not rest on odd divisors alone: it includes powers of two, beginning with $256$.

Each statement has no hypotheses besides the ones written here. All proofs are checked by Lean's kernel. They use Lean's three standard axioms and Mathlib.

## What to read first

[`InfiniteBurnside/Statement.lean`](InfiniteBurnside/Statement.lean) says what is proved. It is one page, imports only Mathlib and uses nothing from the proof:

```lean
abbrev FreeBurnside (α : Type) (n : ℕ) : Type :=
  FreeGroup α ⧸ Subgroup.normalClosure {x : FreeGroup α | ∃ w, x = w ^ n}

def OddFrom93 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 93 ≤ n → Odd n → Infinite (FreeBurnside (Fin m) n)

def EvenFrom366 : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 366 ≤ n → Even n → Infinite (FreeBurnside (Fin m) n)
```

[`InfiniteBurnside/Check.lean`](InfiniteBurnside/Check.lean) proves these statements and prints the axioms. [`InfiniteBurnside/Expanded.lean`](InfiniteBurnside/Expanded.lean) repeats the main theorems with terms of Mathlib only. `Check.lean` also derives two older theorems in the form in which they are posed as formalization problems: [Novikov and Adian](https://lean-lang.org/eval/problems/novikov_adian_burnside_odd/) with Adian's bound, all odd $n \ge 665$, and [Ivanov](https://lean-lang.org/eval/problems/ivanov_burnside_even/), all $n \ge 2^{48}$ divisible by $2^9$.

## Check it yourself

You need [elan](https://github.com/leanprover/elan), Git, about 10 GB of disk space and 8 GB of memory.

```sh
bash check.sh
```

Start from a fresh clone. The script downloads the compiled Mathlib, builds the project, compares the axioms of the main theorems with the expected list, searches the source for gaps, and sends every module under `InfiniteBurnside/` through Lean's kernel a second time. GitHub is set up to run the same script for every push to `main` and every pull request.

Five theorems can also be checked with [Comparator](https://github.com/leanprover/comparator): the three results for odd exponents, for even exponents and for multiples of 8, and the two Lean Eval statements. [`Challenge.lean`](Challenge.lean) contains only the statements, written with nothing but Mathlib. [`Solution.lean`](Solution.lean) has the same statements with proofs. With `comparator`, `lean4export`, `landrun` and `nanoda_bin` in the `PATH`, on Linux:

```sh
lake exe cache get
lake env comparator comparator.json
```

Comparator confirms that the statements agree, that only the three standard axioms are used, and that two kernels accept the proofs, Lean's own and the independent [nanoda](https://github.com/ammkrn/nanoda_lib). The versions that fit Lean 4.28 are in [`.github/workflows/comparator.yml`](.github/workflows/comparator.yml), which runs the same check on GitHub.

You do not have to trust the authors or the comments in the files. You do rely on the page with the statement, on the definitions of free groups and quotients in Mathlib, and on the Lean toolchain: its kernel, and the compiled Mathlib that the script downloads.

## How the proof works

The [proof guide](PROOF.md) explains the ideas on a few pages. The details are in

* [docs/odd.md](docs/odd.md): odd exponents from 93, the main step in words,
* [docs/long-runs.md](docs/long-runs.md): one long case of that proof,
* [docs/even.md](docs/even.md): a guide to the Lean proof for multiples of 8 from 240, and the step to all even exponents from 366.

All of these texts are also in one file, [docs/infinite-burnside-groups.pdf](docs/infinite-burnside-groups.pdf) (83 pages).

| Folder | Content |
| --- | --- |
| `InfiniteBurnside/Odd` | odd exponents from 93, 332 files, no Mathlib |
| `InfiniteBurnside/Even` | multiples of 8 from 240, 119 files |
| `InfiniteBurnside/Join.lean`, `Main.lean` | both parts together: odd from 93, even from 366 |
| `Challenge.lean`, `Solution.lean`, `comparator.json` | the statements alone and with proofs, for Comparator |
| [`formalization.yaml`](formalization.yaml) | what was proved, how it was made, and how it was checked, in the [common format](https://github.com/mathlib-initiative/formalization.yaml) |

## Status

The mathematics and the Lean code were written by AI systems, Claude (Anthropic) and Codex (OpenAI), under human direction. **No expert outside this project has read the proof so far.** The Lean files are the proof. The texts in `docs` explain it. For odd exponents they prove the main step in words and quote five facts that are proved only in Lean. These five are listed at the beginning of section 8 of [docs/odd.md](docs/odd.md). If a text and a Lean file differ, the Lean file counts. The kernel check guarantees that the statements follow from the axioms. It does not say how the proof relates to earlier work, and it does not replace a reader. Comments, questions and corrections are welcome as issues.

## Earlier and related work

That $B(m,n)$ is infinite for large odd $n$ is a theorem of Novikov and Adian (1968, for odd $n \ge 4381$). Adian later lowered the bound to 665. Ivanov and Lysenok proved independently that the groups are infinite for all sufficiently large exponents, powers of two included. Their full proofs appeared in 1994 and 1996, and Lysenok obtained all $n \ge 8000$. [REFERENCES.md](REFERENCES.md) lists the sources we use and other recent results, several of them with Lean proofs.

## License

[Apache 2.0](LICENSE), the license of Lean and Mathlib.

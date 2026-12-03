# Git guide

[Course materials](README.md)

## Get your own copy

A fork is your own copy of the course repository on GitHub. Cloning downloads
that copy to your computer.

First, **fork** [the course repository](https://github.com/ster-oc/PadovaLeanCourse)
to your GitHub account, keeping the name `PadovaLeanCourse`.
Replace `YOUR-USERNAME` below with your GitHub username, then run:

```sh
git clone https://github.com/YOUR-USERNAME/PadovaLeanCourse.git
cd PadovaLeanCourse
git remote add upstream https://github.com/ster-oc/PadovaLeanCourse.git
git fetch upstream
git branch --set-upstream-to=upstream/main main
git config branch.autoSetupMerge inherit
git config remote.pushDefault origin
git config push.default current
git config pull.rebase false
git config pull.ff true
```

`origin` is your fork; `upstream` is the course repository. With this setup,
`main` tracks `upstream/main`, and new branches created from it inherit that
tracking. On those branches, `git pull` gets course updates, while `git push`
sends your work to the branch of the same name in your fork.

## Create a branch

Keep `main` for course updates and make your changes on a separate branch:

```sh
git switch main
git pull
git switch -c my-branch
```

`git switch -c` creates a branch and switches to it. Replace `my-branch` with
the name you want. To return to an existing branch, use `git switch my-branch`.

For a branch you created before configuring inheritance, set its tracking explicitly:

```sh
git branch --set-upstream-to=upstream/main my-branch
```

## Homework: your first pull request

Start from the updated `main` branch and create a branch named `homework`:

```sh
git switch main
git pull
git switch -c homework
```

Inside `partecipants/`, create a file named `NameSurname.md`, replacing
`NameSurname` with your own name and surname, for example `AdaLovelace.md`.
Write your name in the file, then save, commit, and push it:

```sh
git add partecipants/NameSurname.md
git commit -m "Add my participant file"
git push
```

Use your actual filename in the `git add` command.

- `git add` selects changes for the next commit.
- `git commit` records those changes locally.
- `git push` uploads your commits to your fork.

A pull request proposes that your changes be reviewed and merged into the course
repository. On GitHub, open a **pull request** with:

- **Base:** `ster-oc/PadovaLeanCourse`, branch `main`.
- **Head:** `YOUR-USERNAME/PadovaLeanCourse`, branch `homework`.

If the pull request is already open, further commits and `git push` update it.

## Get new course material

Commit your current work, then pull course updates directly into your current branch:

```sh
git pull
lake exe cache get
lake build
```

This also works on `homework`, because it inherits `upstream/main` when created
from `main` with the setup above.

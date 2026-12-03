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

Keep `main` for course updates. Create an `exercises` branch once and reuse it
for your work throughout the course:

```sh
git switch main
git pull
git switch -c exercises
```

`git switch -c exercises` creates the branch and switches to it.
To return to it later, use `git switch exercises`.
More generally, `git switch -c my-branch` creates a branch with the name you choose.

For a branch you created before configuring inheritance, set its tracking explicitly:

```sh
git branch --set-upstream-to=upstream/main my-branch
```

Replace `my-branch` with that branch's name.

## Save your exercise work

On `exercises`, save your files, then commit and push your progress:

```sh
git add .
git commit -m "Save exercise progress"
git push
```

`git add .` selects the changed files, `git commit` records them locally, and
`git push` uploads the commits to `exercises` in your fork.
Keep your exercise solutions in your fork; do not open a pull request for them.

## Get new course material

For each lecture, return to the same `exercises` branch.
If you have uncommitted changes, save and commit them using the commands above
before pulling updates:

```sh
git switch exercises
git pull
lake exe cache get
lake build
```

With this setup, `git pull` merges changes from the course's `upstream/main`
into `exercises`, where you continue working on your solutions.

## Pull-request homework

Follow the [homework instructions](<Lecture2/git homework.md>) to create
`partecipants/NameSurname.md` on a separate `homework` branch starting from `main`.
Open a pull request from that branch when the file is ready.

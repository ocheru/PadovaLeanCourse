## Homework: your first pull request

Commit your exercise work before switching branches.
Start from the updated `main` branch and create a branch named `homework`.

Inside `partecipants/`, create a file named `NameSurname.md`, replacing `NameSurname` with your own name.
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
repository. Go on Github to `YOUR-USERNAME/PadovaLeanCourse`, and Github should tell you automatically to **compare & pull request** your pushed commits. Do it with:

- **Base:** `ster-oc/PadovaLeanCourse`, branch `main`.
- **Head:** `YOUR-USERNAME/PadovaLeanCourse`, branch `homework`.

If the pull request is already open, further commits and `git push` update it.

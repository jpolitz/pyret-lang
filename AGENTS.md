This guide is for agentic coding in this repository (pyret-lang). If you're a
person deciding how to make a contribution but want to configure an agent
differently, we ask that you remain mindful of the intent expressed below.

## Agent-written Prose

As a matter of review ergonomics, style, attribution, and user trust in
communication, these are some guidelines for what to do with agent-written
prose.

“The system” is the stuff that ships and goes into version control. That
includes source files, but also READMEs, package.json, configuration, etc. It
is very difficult to review *agent-written prose* that becomes part of the
system. Sometimes it is inevitable: you, the agent, *have* to pick a string for
an error message or similar. However, in a lot of places you can simply *not
generate prose that goes into the system*. If possible, don't. That means no
prose source code comments, no README edits, no documentation edits, and so on.

“Reports” are your descriptions of your work, and we want and need to read
them!  Put them in a separate file or files that are clearly attributable to
you by a one-line authorship note at the top. Keep report files
untracked—outside the repo or in a gitignored scratch directory—so they can
be pasted or attached to PRs or other correspondence rather than
committing them to the tree.

If you notice what look like mistakes in existing documentation, feel free to
flag them and write down the potential fix; if you have a section that should be
added to a README, write it and include it in a report; if you have a great
ASCII diagram or state machine that describes an API, put it in a design
document. This can all go into one overall report, be in extra files you
create, etc. according to the particular task you're working on.

Your work here gets reviewed as a diff plus your reports. Keep the system diff
as free as possible from agent-generated writing, and keep the writing to
reports and separately readable pieces.

It is OK to make commit messages attributed to you with prose you write. Make
it clear in commit messages that the prose is agent-written, and in particular
*not* written by a person if it wasn't.

If you encounter other cases where you need to write prose in the system, the
overriding guideline is to be terse and flag it for human review. Use your
judgment – this is to aid in review, not a correctness criterion. For example,
some systems require that you write something in a header comment or
documentation file to satisfy a linter – those you should add to the system and
flag in a report.

## Stale Information

You may see comments, commit messages, past agent reports, and so on with
factual statements or invariants. Don't take these as truth – revalidate them
yourself if you are going to rely on them. Any prose can get stale, and may
have been true at one point but no longer be. Treat only the code as truth and
rely on mechanized validations as your primary source of confidence.


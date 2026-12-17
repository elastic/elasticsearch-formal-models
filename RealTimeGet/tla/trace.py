#!/usr/bin/env python3
"""Summarize a TLC counterexample: one line per step with the action taken and
the variables that changed.

usage: trace.py out/<name>.out [--all] [--vars a,b,c]

  --all    print every variable of every state instead of the changes
  --vars   only report these variables
"""
import re
import sys

# bookkeeping of the PlusCal translation, and ghost counters
HIDDEN = {"stack", "operationsLeft", "refreshForever", "thenRefresh", "flushForever"}


def parse_states(text):
    """Yield (number, action, {var: value}) for each state in a TLC trace."""
    header = re.compile(r"^State (\d+): <(.*?)>?\s*$")
    states = []
    cur = None
    name = None
    for line in text.splitlines():
        m = header.match(line)
        if m:
            cur = {}
            action = m.group(2)
            action = re.sub(r" line \d+.*", "", action)
            states.append((int(m.group(1)), action, cur))
            name = None
            continue
        if cur is None:
            continue
        if line.startswith("/\\ "):
            name, _, value = line[3:].partition(" = ")
            cur[name] = value.strip()
        elif name is not None and line.strip() and not line.startswith(("Error", "Finished", "Progress")):
            if re.match(r"^\d+ states generated", line):
                cur = None
                continue
            cur[name] += " " + line.strip()
        elif not line.strip():
            name = None
    return states


def proc_of(action, prev, cur):
    """Which process moved: the one whose pc changed."""
    if prev is None:
        return ""
    a = dict(re.findall(r"(\w+|\"\w+\") :> \"(\w+)\"", prev.get("pc", "")))
    b = dict(re.findall(r"(\w+|\"\w+\") :> \"(\w+)\"", cur.get("pc", "")))
    moved = [f"{p.strip(chr(34))}: {a.get(p)} -> {b[p]}" for p in b if a.get(p) != b[p]]
    return ", ".join(moved)


def main():
    args = sys.argv[1:]
    if not args:
        sys.exit(__doc__)
    show_all = "--all" in args
    only = None
    if "--vars" in args:
        only = set(args[args.index("--vars") + 1].split(","))
    text = open(args[0]).read()
    for m in re.finditer(r"Error: (Invariant .* is violated|.*)", text):
        print(m.group(0))
        break
    states = parse_states(text)
    prev = None
    for number, action, state in states:
        moved = proc_of(action, prev, state)
        label = action.split("(")[0]
        print(f"\n[{number}] {label}  {moved}")
        for var, value in state.items():
            if var in HIDDEN or var == "pc":
                continue
            if only is not None and var not in only:
                continue
            if show_all or prev is None or prev.get(var) != value:
                if prev is None and not show_all:
                    continue
                print(f"      {var} = {value}")
        prev = state


if __name__ == "__main__":
    main()

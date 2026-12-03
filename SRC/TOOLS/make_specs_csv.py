#!/usr/bin/env python3
"""Write specs.csv (repository root) from the /--PRIMARY SPEC docstrings of SPECS_FOR_HUMANS.

    python3 SRC/TOOLS/make_specs_csv.py            write specs.csv
    python3 SRC/TOOLS/make_specs_csv.py --check    fail if specs.csv is not what the docstrings give

Columns: Folder, Topic, Specification description, Lean name. The folders come in the order
Security, Privacy, Stability, Correctness (each even when empty); the topics are the files of a
folder, in the order below; the specs of a topic in the order of the file. The topic is the file
name in plain English. The Lean name is the full name of the proof, VeriMolProofs.<name>: the short
names also exist in the namespaces VeriMol and VeriMolSpec, so a short name would be ambiguous.
"""
import csv, io, re, sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
HUMANS = ROOT / "SRC" / "LEAN" / "SPEC" / "VeriMolSpec" / "SPECS_FOR_HUMANS"
FOLDERS = ["Security", "Privacy", "Stability", "Correctness"]
TOPIC_ORDER = ["SafetyFilter", "Answers", "CommandLine", "Reading", "Rewriting", "RingNumbers",
               "SameMolecule", "ChosenForm", "Canonical", "Molecules", "PerfluoroRule", "Examples"]
TOPIC_NAMES = {"SafetyFilter": "Safety filter", "Answers": "Every request gets an answer",
               "CommandLine": "Command line", "Reading": "Reading SMILES", "Rewriting": "Rewriting",
               "RingNumbers": "Ring numbers", "SameMolecule": "Same molecule, numbered differently",
               "ChosenForm": "Chosen form", "Canonical": "Canonical text",
               "Molecules": "Molecules and canonical texts", "PerfluoroRule": "Perfluoro rule",
               "Examples": "Worked examples"}
SPEC = re.compile(r"/--PRIMARY SPEC\n(.*?)-/\ndef (\S+) : Prop :=", re.S)


def topic_name(stem):
    if stem in TOPIC_NAMES:
        return TOPIC_NAMES[stem]
    words = re.sub(r"(?<=[a-z])(?=[A-Z])", " ", stem).split()
    return " ".join([words[0]] + [w.lower() for w in words[1:]])


def rows():
    out = [["Folder", "Topic", "Specification description", "Lean name"]]
    for folder in FOLDERS:
        out.append([folder, "", "", ""])
        files = sorted((HUMANS / folder).glob("*.lean"),
                       key=lambda p: (TOPIC_ORDER.index(p.stem) if p.stem in TOPIC_ORDER else 99, p.stem))
        for f in files:
            specs = SPEC.findall(f.read_text(encoding="utf-8"))
            if not specs:
                continue
            out.append(["", topic_name(f.stem), "", ""])
            for text, name in specs:
                out.append(["", "", " ".join(text.split()), f"VeriMolProofs.{name}"])
    return out


def render(table):
    buf = io.StringIO()
    csv.writer(buf, lineterminator="\n").writerows(table)
    return buf.getvalue()


def main():
    text = render(rows())
    target = ROOT / "specs.csv"
    if "--check" in sys.argv:
        if not target.exists() or target.read_text(encoding="utf-8") != text:
            sys.exit("specs.csv is not what the PRIMARY SPEC docstrings give; run SRC/TOOLS/make_specs_csv.py")
        print("specs.csv matches the docstrings")
    else:
        target.write_text(text, encoding="utf-8")
        print(f"wrote {target} ({text.count(chr(10)) - 1} rows)")


if __name__ == "__main__":
    main()

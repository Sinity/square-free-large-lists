"""Writes a generated Lean file as a module: its imports and definitions are public."""
import re


def write(path, text):
    m = re.match(r'((?:import \S+\n)*)\n*(/-!.*?-/\n)?', text, re.S)
    imports = m[1].replace('import ', 'public import ')
    with open(path, 'w') as f:
        f.write('module\n\n' + imports + '\n' * bool(imports) + (m[2] or '')
                + '\n' * bool(m[2]) + '@[expose] public section\n\n' + text[m.end():].lstrip('\n'))

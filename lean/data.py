"""Compare the Lean coordinates with the original published tables."""
import argparse
import csv
from pathlib import Path

ROOT = Path(__file__).resolve().parent
NAMES = ['class_14_1', 'class_14_2', 'class_15_1', 'class_15_2',
         'cut_1_x', 'cut_1_y', 'cut_1_z', 'cut_2_x', 'cut_2_y', 'cut_2_z', 'cube51']


def generate(base):
    lines = ['import Mondrian.Basic', '',
             '/-! Integer coordinates from the published reference tables. See data.py. -/',
             'namespace Mondrian', '']
    for name in NAMES:
        lines.append(f'def {name} : List Box := [')
        with (base / (name + '.csv')).open(newline='') as f:
            rows = csv.reader(f)
            if next(rows) != ['id', 'x', 'y', 'z', 'dx', 'dy', 'dz']:
                raise ValueError(name + ' has unexpected columns')
            items = []
            for i, row in enumerate(rows, start=1):
                if len(row) != 7 or int(row[0]) != i:
                    raise ValueError(f'{name} row {i}')
                items.append('  ⟨' + ', '.join(str(int(v)) for v in row[1:]) + '⟩')
            lines.append(',\n'.join(items) + ']')
            lines.append('')
    return '\n'.join(lines) + 'end Mondrian\n'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('base', type=Path, nargs='?', default=ROOT.parent/'reference')
    parser.add_argument('--write', action='store_true', help='Regenerate the Lean data module')
    opts = parser.parse_args()
    data = generate(opts.base)
    dest = ROOT/'Mondrian'/'Data.lean'
    if opts.write:
        dest.write_text(data, encoding='utf-8')
    if dest.read_text(encoding='utf-8') != data:
        raise SystemExit('Lean data differ from reference tables')
    print(f'All {len(NAMES)} tables match the Lean coordinates.')

#!/usr/bin/env python3
"""Rewrap to 100 characters the paragraphs of comments that contain a longer line."""
import re, sys, textwrap
def para(lines):
    if max(map(len, lines)) <= 100: return lines
    m = re.match(r'(\s*)(\* )?', lines[0]); ind, bul = m.group(1), m.group(2) or ''
    txt = ' '.join(l.strip() for l in lines)
    return textwrap.wrap(txt, 100, initial_indent=ind, subsequent_indent=ind + ' ' * len(bul),
                         break_long_words=False, break_on_hyphens=False)
for f in sys.argv[1:]:
    out, buf, inside = [], [], False
    def flush():
        global buf
        if buf: out.extend(para(buf)); buf = []
    for l in open(f).read().split('\n'):
        start = l.lstrip().startswith(('/--', '/-!')) and not inside
        if start: inside = True
        if inside:
            if not l.strip() or l.strip() in ('/-!', '-/') or l.startswith('#'): flush(); out.append(l)
            else:
                if l.lstrip().startswith('* '): flush()
                buf.append(l)
            if l.rstrip().endswith('-/'): flush(); inside = False
        else: out.append(l)
    flush()
    open(f, 'w').write('\n'.join(out))

# KPI history

Written by the `kpi` workflow after every merge that changes the compiler; the KPIs are defined in [docs/kpi.md](../main/docs/kpi.md). Hosted Linux runners: ratios of runs on one machine, negative is faster or lighter.

## Now: `51f4ac9f3`, 2026-12-31

Wall time against tsrs Version 7.1.0-beta (tsrs 7.1.0-beta.tsrs3, microsoft/TypeScript@3e9236361fa9).

### Compiler

| Project | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| effect | -9.07 % won | -10.18 % won | -15.52 % won | -16.93 % won | -11.74 % won | -8.20 % won |
| hono | -3.86 % won | -6.97 % won | -11.07 % won | -12.22 % won | -5.58 % won | -9.50 % won |
| next | -4.06 % won | -3.95 % won | -7.68 % won | -7.68 % won | -3.48 % won | -4.33 % won |
| playwright | +1.58 % lost | -1.08 % won | -5.22 % won | -10.23 % won | -8.50 % won | -7.91 % won |
| typescript | -6.35 % won | -11.51 % won | -6.43 % won | -14.76 % won | -8.67 % won | -19.03 % won |
| vscode | -9.35 % won | -7.41 % won | -12.57 % won | -9.78 % won | -5.79 % won | -1.85 % won |
| vue | -11.57 % won | -9.59 % won | -13.82 % won | -15.41 % won | -11.63 % won | -9.90 % won |
| zod | -18.77 % won | -18.88 % won | -21.07 % won | -22.35 % won | -4.78 % won | -5.84 % won |

### Editor

| Project | editor, opening | editor, typing | editor, all at once | editor, browsing |
| --- | ---: | ---: | ---: | ---: |
| effect | +2.79 % tied | +1.14 % tied | +5.10 % lost | -10.75 % won |
| hono | +22.89 % lost | -18.72 % won | -7.71 % won | -11.09 % won |
| next | +20.96 % lost | +8.51 % lost | -1.75 % tied | -11.87 % won |
| playwright | +25.04 % lost | -9.03 % won | -7.52 % won | -13.93 % won |
| typescript | -8.53 % won | -9.87 % won | -18.25 % won | -10.26 % won |
| vscode | +14.50 % lost | -26.41 % won | -23.67 % won | -9.48 % won |
| vue | +13.04 % lost | -14.40 % won | -19.38 % won | -13.85 % won |
| zod | +0.39 % tied | -22.77 % won | -31.03 % won | -16.49 % won |

## History

### Compiler

| Commit | Date | Won, tied, lost | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `51f4ac9f3` | 2026-12-31 | 47, 0, 1 | -7.86 % | -8.84 % | -11.81 % | -13.78 % | -7.57 % | -8.45 % | +49.22 % | +0.18 % |

### Editor

| Commit | Date | Won, tied, lost | editor, opening | editor, typing | editor, all at once | editor, browsing | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `51f4ac9f3` | 2026-12-31 | 21, 4, 7 | +10.80 % | -12.12 % | -13.77 % | -12.24 % | +54.12 % | -47.25 % |

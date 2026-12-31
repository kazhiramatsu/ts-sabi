# KPI history

Written by the `kpi` workflow after every merge that changes the compiler; the KPIs are defined in [docs/kpi.md](../main/docs/kpi.md). Hosted Linux runners: ratios of runs on one machine, negative is faster or lighter.

## Now: `ec4e90def`, 2026-12-31

Wall time against tsrs Version 7.1.0-beta (tsrs 7.1.0-beta.tsrs3, microsoft/TypeScript@3e9236361fa9).

### Compiler

| Project | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| effect | -8.44 % won | -10.86 % won | -14.52 % won | -14.96 % won | -10.38 % won | -8.65 % won |
| hono | -9.94 % won | -10.19 % won | -12.44 % won | -14.69 % won | -5.52 % won | -11.07 % won |
| next | -6.24 % won | -5.69 % won | -9.14 % won | -9.33 % won | -4.02 % won | -4.73 % won |
| playwright | -0.42 % tied | -3.10 % won | -7.11 % won | -10.28 % won | -9.89 % won | -8.35 % won |
| typescript | -7.35 % won | -8.80 % won | -7.61 % won | -5.72 % won | -9.04 % won | -14.55 % won |
| vscode | -6.30 % won | -2.98 % won | -10.87 % won | -4.99 % won | -6.67 % won | +0.54 % tied |
| vue | -12.80 % won | -10.16 % won | -13.44 % won | -14.53 % won | -12.17 % won | -9.53 % won |
| zod | -17.11 % won | -15.96 % won | -19.55 % won | -21.99 % won | -5.77 % won | -6.44 % won |

### Editor

| Project | editor, opening | editor, typing | editor, all at once | editor, browsing |
| --- | ---: | ---: | ---: | ---: |
| effect | -9.00 % won | -4.90 % won | +3.85 % lost | -13.57 % won |
| hono | -24.45 % won | -19.55 % won | -15.73 % won | -10.73 % won |
| next | -13.76 % won | -33.89 % won | -51.13 % won | -7.19 % won |
| playwright | -7.46 % won | -9.40 % won | +0.50 % tied | -13.28 % won |
| typescript | -7.42 % won | -8.23 % won | -16.90 % won | -14.05 % won |
| vscode | -5.03 % won | -32.18 % won | -26.28 % won | -18.67 % won |
| vue | -13.91 % won | -11.63 % won | -14.93 % won | -14.20 % won |
| zod | -11.05 % won | -27.84 % won | -34.16 % won | -22.18 % won |

## History

### Compiler

| Commit | Date | Won, tied, lost | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `ec4e90def` | 2026-12-31 | 46, 2, 0 | -8.69 % | -8.56 % | -11.92 % | -12.22 % | -7.97 % | -7.94 % | +49.27 % | -0.17 % |
| `51f4ac9f3` | 2026-12-31 | 47, 0, 1 | -7.86 % | -8.84 % | -11.81 % | -13.78 % | -7.57 % | -8.45 % | +49.22 % | +0.18 % |

### Editor

| Commit | Date | Won, tied, lost | editor, opening | editor, typing | editor, all at once | editor, browsing | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `ec4e90def` | 2026-12-31 | 30, 1, 1 | -11.70 % | -19.19 % | -21.28 % | -14.34 % | +41.78 % | -10.09 % |
| `51f4ac9f3` | 2026-12-31 | 21, 4, 7 | +10.80 % | -12.12 % | -13.77 % | -12.24 % | +54.12 % | -47.25 % |

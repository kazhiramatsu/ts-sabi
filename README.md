# KPI history

Written by the `kpi` workflow after every merge that changes the compiler; the KPIs are defined in [docs/kpi.md](../main/docs/kpi.md). Hosted Linux runners: ratios of runs on one machine, negative is faster or lighter.

## Now: `28ebfd101`, 2027-01-01

Wall time against tsrs Version 7.1.0-beta (tsrs 7.1.0-beta.tsrs3, microsoft/TypeScript@3e9236361fa9).

### Compiler

| Project | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| effect | -5.77 % won | -7.67 % won | -10.61 % won | -9.57 % won | -6.32 % won | -2.67 % won |
| hono | -10.35 % won | -9.91 % won | -14.58 % won | -12.82 % won | -9.74 % won | -11.47 % won |
| next | -6.05 % won | -6.23 % won | -9.20 % won | -9.88 % won | -3.67 % won | -4.29 % won |
| playwright | -3.95 % won | -8.79 % won | -10.03 % won | -12.30 % won | -8.64 % won | -9.03 % won |
| typescript | -6.39 % won | -9.94 % won | -7.16 % won | -12.94 % won | -9.11 % won | -17.40 % won |
| vscode | -6.54 % won | -1.35 % won | -9.70 % won | -7.57 % won | -6.02 % won | -1.29 % won |
| vue | -13.75 % won | -13.23 % won | -13.83 % won | -16.09 % won | -10.87 % won | -9.71 % won |
| zod | -15.40 % won | -14.54 % won | -17.89 % won | -19.25 % won | -4.30 % won | -5.03 % won |

### Editor

| Project | editor, opening | editor, typing | editor, all at once | editor, browsing |
| --- | ---: | ---: | ---: | ---: |
| effect | -13.17 % won | -1.97 % tied | -2.64 % tied | -12.12 % won |
| hono | -23.95 % won | -18.09 % won | -21.59 % won | -11.49 % won |
| next | -6.42 % won | -23.36 % won | -41.84 % won | -7.04 % won |
| playwright | -7.34 % won | -5.87 % won | -6.73 % won | -14.22 % won |
| typescript | -4.42 % won | -11.32 % won | -18.74 % won | -9.53 % won |
| vscode | -7.77 % won | -19.07 % won | -21.75 % won | -12.61 % won |
| vue | -12.65 % won | -10.06 % won | -17.03 % won | -11.21 % won |
| zod | -17.14 % won | -23.81 % won | -31.13 % won | -20.26 % won |

## History

### Compiler

| Commit | Date | Won, tied, lost | --noEmit, one thread | emit, one thread | --noEmit, default settings | emit, default settings | --noEmit, preset | emit, preset | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `28ebfd101` | 2027-01-01 | 48, 0, 0 | -8.61 % | -9.04 % | -11.69 % | -12.62 % | -7.37 % | -7.75 % | +49.68 % | -0.06 % |
| `ec4e90def` | 2026-12-31 | 46, 2, 0 | -8.69 % | -8.56 % | -11.92 % | -12.22 % | -7.97 % | -7.94 % | +49.27 % | -0.17 % |
| `51f4ac9f3` | 2026-12-31 | 47, 0, 1 | -7.86 % | -8.84 % | -11.81 % | -13.78 % | -7.57 % | -8.45 % | +49.22 % | +0.18 % |

### Editor

| Commit | Date | Won, tied, lost | editor, opening | editor, typing | editor, all at once | editor, browsing | Peak against tsrs | Time against the commit before |
| --- | --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `28ebfd101` | 2027-01-01 | 30, 2, 0 | -11.83 % | -14.53 % | -21.08 % | -12.39 % | +40.67 % | -0.10 % |
| `ec4e90def` | 2026-12-31 | 30, 1, 1 | -11.70 % | -19.19 % | -21.28 % | -14.34 % | +41.78 % | -10.09 % |
| `51f4ac9f3` | 2026-12-31 | 21, 4, 7 | +10.80 % | -12.12 % | -13.77 % | -12.24 % | +54.12 % | -47.25 % |

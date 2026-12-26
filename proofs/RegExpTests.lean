import RegExpExact

namespace ECMA.RegExp
open JSText

open Source

set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

private def binaryWordTS := letters "export function binaryWord(text: string): boolean {
    return /^(?:a|b)*$/.test(text);
}

function binaryWord_ensures(input: string, result: boolean): boolean {
    return result === /^[ab]*$/.test(input);
}
"
private def binaryWordJS := letters "export function binaryWord(text) {
    return /^(?:a|b)*$/.test(text);
}
function binaryWord_ensures(input, result) {
    return result === /^[ab]*$/.test(input);
}
"

private def decimalTokenTS := letters "export function decimalToken(text: string): boolean {
    return /^\\d{2,4}$/.test(text);
}

function decimalToken_ensures(input: string, result: boolean): boolean {
    return result === /^[0-9][0-9][0-9]?[0-9]?$/.test(input);
}
"
private def decimalTokenJS := letters "export function decimalToken(text) {
    return /^\\d{2,4}$/.test(text);
}
function decimalToken_ensures(input, result) {
    return result === /^[0-9][0-9][0-9]?[0-9]?$/.test(input);
}
"

private def oneUnitTS := letters "export function oneUnit(text: string): boolean {
    return /^.$/s.test(text);
}

function oneUnit_ensures(input: string, result: boolean): boolean {
    return result === /^[\\s\\S]$/.test(input);
}
"
private def oneUnitJS := letters "export function oneUnit(text) {
    return /^.$/s.test(text);
}
function oneUnit_ensures(input, result) {
    return result === /^[\\s\\S]$/.test(input);
}
"

private def lacksPairTS := letters "export function lacksPair(text: string): boolean {
    return !/(?:ab)+?/.test(text);
}

function lacksPair_ensures(input: string, result: boolean): boolean {
    return result !== /ab/.test(input);
}
"
private def lacksPairJS := letters "export function lacksPair(text) {
    return !/(?:ab)+?/.test(text);
}
function lacksPair_ensures(input, result) {
    return result !== /ab/.test(input);
}
"

private def dotFaultTS := letters "export function dotFault(text: string): boolean {
    return /^.$/.test(text);
}

function dotFault_ensures(input: string, result: boolean): boolean {
    return result === /^[^]$/.test(input);
}
"
private def dotFaultJS := letters "export function dotFault(text) {
    return /^.$/.test(text);
}
function dotFault_ensures(input, result) {
    return result === /^[^]$/.test(input);
}
"

private def surrogateFaultTS := letters "export function surrogateFault(text: string): boolean {
    return /^😀$/.test(text);
}

function surrogateFault_ensures(input: string, result: boolean): boolean {
    return result === /^[😀]$/.test(input);
}
"
private def surrogateFaultJS := letters "export function surrogateFault(text) {
    return /^😀$/.test(text);
}
function surrogateFault_ensures(input, result) {
    return result === /^[😀]$/.test(input);
}
"

private def emptyFaultTS := letters "export function emptyFault(text: string): boolean {
    return /^a*$/.test(text);
}

function emptyFault_ensures(input: string, result: boolean): boolean {
    return result === /^a+$/.test(input);
}
"
private def emptyFaultJS := letters "export function emptyFault(text) {
    return /^a*$/.test(text);
}
function emptyFault_ensures(input, result) {
    return result === /^a+$/.test(input);
}
"

private def suffixFaultTS := letters "export function suffixFault(text: string): boolean {
    return /^ab+$/.test(text);
}

function suffixFault_ensures(input: string, result: boolean): boolean {
    return result === /ab+/.test(input);
}
"
private def suffixFaultJS := letters "export function suffixFault(text) {
    return /^ab+$/.test(text);
}
function suffixFault_ensures(input, result) {
    return result === /ab+/.test(input);
}
"

private theorem binaryWord_case : ProgramCorrect binaryWordTS binaryWordJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem decimalToken_case : ProgramCorrect decimalTokenTS decimalTokenJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem oneUnit_case : ProgramCorrect oneUnitTS oneUnitJS := by
  exact decide_pair_iff.mp (by decide +kernel)

private theorem lacksPair_case : ProgramCorrect lacksPairTS lacksPairJS := by
  exact decide_pair_iff.mp (by decide +kernel)

example :
    ∃ f, readPair dotFaultTS dotFaultJS = some f ∧
      ShortestFailure dotFaultTS dotFaultJS f [10] ∧
      f.returned [10] = false ∧ f.wanted [10] = true := by
  let f := (readPair dotFaultTS dotFaultJS).get (by decide +kernel)
  have parsed : readPair dotFaultTS dotFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

example :
    ∃ f, readPair surrogateFaultTS surrogateFaultJS = some f ∧
      ShortestFailure surrogateFaultTS surrogateFaultJS f [0xd83d] ∧
      f.returned [0xd83d] = false ∧ f.wanted [0xd83d] = true := by
  let f := (readPair surrogateFaultTS surrogateFaultJS).get (by decide +kernel)
  have parsed : readPair surrogateFaultTS surrogateFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

example :
    ∃ f, readPair emptyFaultTS emptyFaultJS = some f ∧
      ShortestFailure emptyFaultTS emptyFaultJS f [] ∧
      f.returned [] = true ∧ f.wanted [] = false := by
  let f := (readPair emptyFaultTS emptyFaultJS).get (by decide +kernel)
  have parsed : readPair emptyFaultTS emptyFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

example :
    ∃ f, readPair suffixFaultTS suffixFaultJS = some f ∧
      ShortestFailure suffixFaultTS suffixFaultJS f [0,97,98] ∧
      f.returned [0,97,98] = false ∧ f.wanted [0,97,98] = true := by
  let f := (readPair suffixFaultTS suffixFaultJS).get (by decide +kernel)
  have parsed : readPair suffixFaultTS suffixFaultJS = some f := (Option.some_get _).symm
  exact ⟨f, parsed, exact_failure parsed (by unfold f; decide +kernel),
    by unfold f; decide +kernel, by unfold f; decide +kernel⟩

end ECMA.RegExp

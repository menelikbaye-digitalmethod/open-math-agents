#!/usr/bin/env python3
"""Builds lib/places.ts: towns and regions -> country, for lib/country.ts.

Source: GeoNames (https://www.geonames.org, CC BY 4.0), files cities15000.txt (every town of 15,000 people or more) and
admin1CodesASCII.txt (first-level regions: states, regions, provinces). Run:
  python3 -I scripts/build_places.py <dir with cities15000.txt and admin1CodesASCII.txt> > lib/places.ts
A name is kept only when it points to one country: a town name used in several countries is kept for the largest only
when it is at least 5 times larger than the next one (Paris, France 2.1 M against Paris, Texas 25 k), else dropped
(Valencia, Spain against Valencia, Venezuela; Cambridge). Region names shared by two countries are dropped. Common words
that are also a town (Normal, Mobile, Orange...) are dropped unless the town has 100,000 people or more (Nice).
Names are normalised as lib/country.ts norm: NFKD, accents (U+0300-U+036F) removed, lower case, spaces collapsed.
"""
import collections, re, sys, unicodedata

RATIO = 5
WORD_MIN_POP = 100_000
COUNTRIES = set("AD AE AF AG AL AM AO AR AT AU AZ BA BB BD BE BF BG BH BI BJ BN BO BR BS BT BW BY BZ CA CD CF CG CH CI CL CM CN CO CR CU CV CY CZ DE DJ DK DM DO DZ EC EE EG ER ES ET FI FJ FR GA GB GD GE GH GM GN GQ GR GT GW GY HK HN HR HT HU ID IE IL IN IQ IR IS IT JM JO JP KE KG KH KM KN KP KR KW KZ LA LB LC LI LK LR LS LT LU LV LY MA MC MD ME MG MK ML MM MN MO MR MT MU MV MW MX MY MZ NA NE NG NI NL NO NP NZ OM PA PE PG PH PK PL PR PS PT PY QA RO RS RU RW SA SC SD SE SG SI SK SL SM SN SO SR SS SV SY SZ TD TG TH TJ TL TM TN TR TT TW TZ UA UG US UY UZ VA VE VN YE ZA ZM ZW".split())
# Words people write in a location field that are also the name of some town or region somewhere.
WORDS = set("""home remote earth world internet online cloud mobile normal orange reading university college center centre
central north south east west northern southern eastern western city town village nowhere everywhere anywhere global
worldwide space moon mars here there local unknown none null planet universe heaven hell matrix lab labs office campus
europe asia africa america americas oceania antarctica pacific atlantic mediterranean middle east coast island islands
river lake mountain mountains valley hill hills bay beach port harbor harbour park garden station airport market bridge
union independence liberty victory freedom paradise eden zion bethlehem nazareth hope providence concord harmony unity
peace temple church mission trinity grace faith joy friendship opportunity enterprise commerce industry progress
success plenty fortune prosperity eureka utopia phoenix aurora orion apollo atlas titan olympus jupiter saturn venus
mercury neptune pluto sun star gold silver diamond crystal ruby pearl jade amber coral ivory ebony rose lily iris
daisy violet ivy holly hazel laurel olive oak pine cedar maple willow birch ash elm palm palmira bath split sale
batman tiger lion eagle hawk falcon raven fox wolf bear deer buffalo bison moose elk beaver otter dolphin whale
shark marine navy army royal crown king queen prince princess duke earl lord lady saint santa san sao st rock stone
iron steel copper tin lead zinc nickel cobalt carbon lambda alpha beta gamma delta epsilon omega sigma zeta theta
math maths mathematics science physics lean code coding github gitlab linux unix data ai ml deep learning research
student students school academy institute dev developer engineer engineering software hardware startup company
corp inc ltd llc gmbh team group studio labs nomad digital virtual cyberspace metaverse web net com org edu
""".split())

def norm(s):
    s = unicodedata.normalize("NFKD", s)
    s = "".join(ch for ch in s if not ("̀" <= ch <= "ͯ"))
    return re.sub(r"\s+", " ", s.lower()).strip()

def main(d):
    pop = collections.defaultdict(lambda: collections.defaultdict(int))
    with open(f"{d}/cities15000.txt", encoding="utf-8") as f:
        for line in f:
            c = line.rstrip("\n").split("\t")
            cc, p = c[8], int(c[14] or 0)
            if cc not in COUNTRIES:
                continue
            for name in {c[1], c[2]}:
                k = norm(name)
                if len(k) >= 3:
                    pop[k][cc] = max(pop[k][cc], p)
    out = {}
    for k, by in pop.items():
        ranked = sorted(by.items(), key=lambda x: -x[1])
        if len(ranked) > 1 and ranked[0][1] < RATIO * ranked[1][1]:
            continue
        cc, p = ranked[0]
        if k in WORDS and p < WORD_MIN_POP:
            continue
        out[k] = cc
    regions = collections.defaultdict(set)
    with open(f"{d}/admin1CodesASCII.txt", encoding="utf-8") as f:
        for line in f:
            c = line.rstrip("\n").split("\t")
            cc = c[0].split(".")[0]
            if cc not in COUNTRIES:
                continue
            for name in {c[1], c[2]}:
                k = norm(name)
                if len(k) >= 3:
                    regions[k].add(cc)
    for k, ccs in regions.items():
        if len(ccs) != 1 or k in WORDS:
            continue
        cc = next(iter(ccs))
        if k in pop:  # also a town: keep the town's answer only when it is the same country
            if out.get(k) not in (None, cc):
                out.pop(k, None)
            elif all(x == cc for x in pop[k]):
                out[k] = cc
            continue
        out[k] = cc
    by_cc = collections.defaultdict(list)
    for k, cc in out.items():
        if "\t" in k or "\n" in k or "`" in k or "\\" in k or "${" in k:
            continue
        by_cc[cc].append(k)
    body = "\n".join(f"{cc}\t" + "\t".join(sorted(ks)) for cc, ks in sorted(by_cc.items()))
    print("// Generated by scripts/build_places.py from GeoNames (https://www.geonames.org, CC BY 4.0): towns of 15,000 people or")
    print("// more and first-level regions, each name pointing to one country only. Do not edit by hand: run the script again.")
    print(f"// {sum(len(v) for v in by_cc.values())} names. One line per country: the ISO code, then its names, tab-separated.")
    print("export const PLACES_VERSION = 1;")
    print("export const GAZETTEER = `" + body + "`;")

if __name__ == "__main__":
    main(sys.argv[1])

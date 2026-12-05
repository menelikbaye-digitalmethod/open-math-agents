/**
 * The country a contributor wrote in the free-text "location" field of their public GitHub profile, as an ISO 3166-1
 * alpha-2 code, or null when it names none we can place ("Earth", "Remote", "", "the internet"). Offline and pure: a
 * small table of country names (English and a few native spellings), common cities and regions, US states, ISO codes
 * and flag emoji, then every town of 15,000 people or more and every first-level region (lib/places.ts, from GeoNames)
 * whose name points to one country only. It reads what the person wrote about themselves; it says nothing about nationality and is never
 * verified. Ambiguous names (Georgia, Jersey…) are left unplaced rather than guessed. Tests: tests/rankings.test.mjs.
 */
import { GAZETTEER, PLACES_VERSION } from "@/lib/places";

/** Bumped whenever the tables change, so profiles placed nowhere by an older table are read again (lib/ghcountry.ts). */
export const COUNTRY_TABLE_VERSION = PLACES_VERSION;

/** ISO 3166-1 alpha-2 code and English short name. */
const ISO = `AD Andorra|AE United Arab Emirates|AF Afghanistan|AG Antigua and Barbuda|AL Albania|AM Armenia|AO Angola|AR Argentina|AT Austria|AU Australia|AZ Azerbaijan|BA Bosnia and Herzegovina|BB Barbados|BD Bangladesh|BE Belgium|BF Burkina Faso|BG Bulgaria|BH Bahrain|BI Burundi|BJ Benin|BN Brunei|BO Bolivia|BR Brazil|BS Bahamas|BT Bhutan|BW Botswana|BY Belarus|BZ Belize|CA Canada|CD DR Congo|CF Central African Republic|CG Republic of the Congo|CH Switzerland|CI Côte d'Ivoire|CL Chile|CM Cameroon|CN China|CO Colombia|CR Costa Rica|CU Cuba|CV Cape Verde|CY Cyprus|CZ Czechia|DE Germany|DJ Djibouti|DK Denmark|DM Dominica|DO Dominican Republic|DZ Algeria|EC Ecuador|EE Estonia|EG Egypt|ER Eritrea|ES Spain|ET Ethiopia|FI Finland|FJ Fiji|FR France|GA Gabon|GB United Kingdom|GD Grenada|GE Georgia|GH Ghana|GM Gambia|GN Guinea|GQ Equatorial Guinea|GR Greece|GT Guatemala|GW Guinea-Bissau|GY Guyana|HK Hong Kong|HN Honduras|HR Croatia|HT Haiti|HU Hungary|ID Indonesia|IE Ireland|IL Israel|IN India|IQ Iraq|IR Iran|IS Iceland|IT Italy|JM Jamaica|JO Jordan|JP Japan|KE Kenya|KG Kyrgyzstan|KH Cambodia|KM Comoros|KN Saint Kitts and Nevis|KP North Korea|KR South Korea|KW Kuwait|KZ Kazakhstan|LA Laos|LB Lebanon|LC Saint Lucia|LI Liechtenstein|LK Sri Lanka|LR Liberia|LS Lesotho|LT Lithuania|LU Luxembourg|LV Latvia|LY Libya|MA Morocco|MC Monaco|MD Moldova|ME Montenegro|MG Madagascar|MK North Macedonia|ML Mali|MM Myanmar|MN Mongolia|MO Macao|MR Mauritania|MT Malta|MU Mauritius|MV Maldives|MW Malawi|MX Mexico|MY Malaysia|MZ Mozambique|NA Namibia|NE Niger|NG Nigeria|NI Nicaragua|NL Netherlands|NO Norway|NP Nepal|NZ New Zealand|OM Oman|PA Panama|PE Peru|PG Papua New Guinea|PH Philippines|PK Pakistan|PL Poland|PR Puerto Rico|PS Palestine|PT Portugal|PY Paraguay|QA Qatar|RO Romania|RS Serbia|RU Russia|RW Rwanda|SA Saudi Arabia|SC Seychelles|SD Sudan|SE Sweden|SG Singapore|SI Slovenia|SK Slovakia|SL Sierra Leone|SM San Marino|SN Senegal|SO Somalia|SR Suriname|SS South Sudan|SV El Salvador|SY Syria|SZ Eswatini|TD Chad|TG Togo|TH Thailand|TJ Tajikistan|TL Timor-Leste|TM Turkmenistan|TN Tunisia|TR Türkiye|TT Trinidad and Tobago|TW Taiwan|TZ Tanzania|UA Ukraine|UG Uganda|US United States|UY Uruguay|UZ Uzbekistan|VA Vatican City|VE Venezuela|VN Vietnam|YE Yemen|ZA South Africa|ZM Zambia|ZW Zimbabwe`;

export const COUNTRY_NAMES: Record<string, string> = Object.fromEntries(ISO.split("|").map((e) => [e.slice(0, 2), e.slice(3)]));

/** Other ways people write a country (normalised: lower case, no accents). */
const ALIASES: Record<string, string> = {
  usa: "US", "u.s.a.": "US", "u.s.": "US", "united states of america": "US", america: "US", "the united states": "US", "etats-unis": "US",
  uk: "GB", "u.k.": "GB", "great britain": "GB", britain: "GB", england: "GB", scotland: "GB", wales: "GB", "northern ireland": "GB",
  deutschland: "DE", allemagne: "DE", espana: "ES", espagne: "ES", italia: "IT", italie: "IT", brasil: "BR", bresil: "BR",
  nederland: "NL", "the netherlands": "NL", holland: "NL", "pays-bas": "NL", schweiz: "CH", suisse: "CH", svizzera: "CH",
  osterreich: "AT", polska: "PL", sverige: "SE", norge: "NO", danmark: "DK", suomi: "FI", "česko": "CZ", cesko: "CZ",
  "czech republic": "CZ", hellas: "GR", turkey: "TR", turkiye: "TR", "russian federation": "RU", "россия": "RU",
  "україна": "UA", "中国": "CN", "中國": "CN", prc: "CN", "mainland china": "CN", "p.r. china": "CN", "pr china": "CN",
  "日本": "JP", nippon: "JP", korea: "KR", "republic of korea": "KR", "한국": "KR", "대한민국": "KR", "台灣": "TW", "台湾": "TW",
  "香港": "HK", "hong kong sar": "HK", "viet nam": "VN", uae: "AE", "u.a.e.": "AE", emirates: "AE", "ivory coast": "CI",
  "cote d'ivoire": "CI", "south africa": "ZA", "new zealand": "NZ", aotearoa: "NZ", "bharat": "IN", "भारत": "IN",
  mexique: "MX", "méxico": "MX", "persia": "IR", "macau": "MO", "burma": "MM", "swaziland": "SZ", "east timor": "TL",
  "macedonia": "MK", "drc": "CD", "democratic republic of the congo": "CD", "vatican": "VA", "kingdom of saudi arabia": "SA", ksa: "SA",
  "the bahamas": "BS", "the gambia": "GM", "cabo verde": "CV", "belgique": "BE", "belgie": "BE", "portugal": "PT", "eire": "IE",
};

/** Common cities and regions (normalised). Only unambiguous ones. */
const PLACES: Record<string, string> = {
  // United States
  "sf bay area": "US", "bay area": "US", "sf": "US", "san francisco": "US", "silicon valley": "US", "new york": "US", "new york city": "US",
  nyc: "US", "los angeles": "US", seattle: "US", boston: "US", chicago: "US", austin: "US", "palo alto": "US",
  "mountain view": "US", "menlo park": "US", berkeley: "US", "san jose": "US", "san diego": "US", denver: "US", atlanta: "US",
  pittsburgh: "US", princeton: "US", "washington dc": "US", "washington, d.c.": "US", "washington d.c.": "US", dc: "US",
  philadelphia: "US", houston: "US", dallas: "US", miami: "US", portland: "US", "salt lake city": "US", brooklyn: "US", manhattan: "US",
  // Canada
  toronto: "CA", montreal: "CA", vancouver: "CA", ottawa: "CA", waterloo: "CA", calgary: "CA", edmonton: "CA", quebec: "CA", ontario: "CA",
  "british columbia": "CA", alberta: "CA",
  // Europe
  paris: "FR", lyon: "FR", marseille: "FR", toulouse: "FR", grenoble: "FR", bordeaux: "FR", lille: "FR", nantes: "FR", strasbourg: "FR",
  "ile-de-france": "FR", london: "GB", oxford: "GB", edinburgh: "GB", manchester: "GB", bristol: "GB", glasgow: "GB",
  berlin: "DE", munich: "DE", "munchen": "DE", hamburg: "DE", frankfurt: "DE", cologne: "DE", koln: "DE", stuttgart: "DE", bonn: "DE",
  heidelberg: "DE", amsterdam: "NL", rotterdam: "NL", utrecht: "NL", delft: "NL", eindhoven: "NL", "the hague": "NL",
  zurich: "CH", geneva: "CH", geneve: "CH", lausanne: "CH", basel: "CH", bern: "CH", vienna: "AT", wien: "AT",
  madrid: "ES", barcelona: "ES", rome: "IT", roma: "IT", milan: "IT", milano: "IT", turin: "IT", torino: "IT",
  lisbon: "PT", lisboa: "PT", porto: "PT", brussels: "BE", bruxelles: "BE", leuven: "BE", ghent: "BE", copenhagen: "DK",
  stockholm: "SE", oslo: "NO", helsinki: "FI", dublin: "IE", warsaw: "PL", warszawa: "PL", krakow: "PL", prague: "CZ", praha: "CZ",
  budapest: "HU", bucharest: "RO", sofia: "BG", athens: "GR", kyiv: "UA", kiev: "UA", moscow: "RU", "saint petersburg": "RU",
  "st petersburg": "RU", istanbul: "TR", ankara: "TR", tallinn: "EE", riga: "LV", vilnius: "LT", belgrade: "RS", zagreb: "HR",
  ljubljana: "SI", bratislava: "SK", reykjavik: "IS", minsk: "BY",
  // Asia
  tokyo: "JP", osaka: "JP", kyoto: "JP", "東京": "JP", seoul: "KR", "서울": "KR", beijing: "CN", shanghai: "CN", shenzhen: "CN",
  hangzhou: "CN", guangzhou: "CN", nanjing: "CN", wuhan: "CN", chengdu: "CN", "北京": "CN", "上海": "CN", "深圳": "CN", "杭州": "CN",
  taipei: "TW", hsinchu: "TW", "台北": "TW", bangalore: "IN", bengaluru: "IN", mumbai: "IN", delhi: "IN", "new delhi": "IN",
  hyderabad: "IN", chennai: "IN", pune: "IN", kolkata: "IN", noida: "IN", gurgaon: "IN", gurugram: "IN", singapore: "SG",
  "kuala lumpur": "MY", jakarta: "ID", bangkok: "TH", manila: "PH", hanoi: "VN", "ho chi minh city": "VN", saigon: "VN",
  dhaka: "BD", karachi: "PK", lahore: "PK", islamabad: "PK", tehran: "IR", "tel aviv": "IL", jerusalem: "IL", haifa: "IL",
  dubai: "AE", "abu dhabi": "AE", riyadh: "SA", doha: "QA", almaty: "KZ", tashkent: "UZ", kathmandu: "NP", colombo: "LK",
  // Regions written in their own language (the GeoNames regions are in English) and research campuses
  bretagne: "FR", normandie: "FR", "nouvelle-aquitaine": "FR", occitanie: "FR", "auvergne-rhone-alpes": "FR", "hauts-de-france": "FR",
  "grand est": "FR", "pays de la loire": "FR", "centre-val de loire": "FR", "bourgogne-franche-comte": "FR", corse: "FR",
  "provence-alpes-cote d'azur": "FR", paca: "FR", "cote d'azur": "FR", saclay: "FR", "paris-saclay": "FR", "sophia antipolis": "FR",
  bayern: "DE", "baden-wurttemberg": "DE", "nordrhein-westfalen": "DE", niedersachsen: "DE", sachsen: "DE", hessen: "DE",
  catalunya: "ES", cataluna: "ES", andalucia: "ES", euskadi: "ES", lombardia: "IT", toscana: "IT", piemonte: "IT", lazio: "IT",
  // Oceania, Africa, Americas
  sydney: "AU", melbourne: "AU", brisbane: "AU", perth: "AU", canberra: "AU", adelaide: "AU", auckland: "NZ", wellington: "NZ",
  "cape town": "ZA", johannesburg: "ZA", lagos: "NG", nairobi: "KE", cairo: "EG", casablanca: "MA", accra: "GH", "addis ababa": "ET",
  kigali: "RW", tunis: "TN", "sao paulo": "BR", "rio de janeiro": "BR", "buenos aires": "AR", santiago: "CL", bogota: "CO",
  medellin: "CO", lima: "PE", "mexico city": "MX", cdmx: "MX", guadalajara: "MX", montevideo: "UY", caracas: "VE", quito: "EC",
};

/** US states and two-letter postal codes (only read after a city: "Austin, TX"). */
const US_STATES = "alabama|alaska|arizona|arkansas|california|colorado|connecticut|delaware|florida|hawaii|idaho|illinois|indiana|iowa|kansas|kentucky|louisiana|maine|maryland|massachusetts|michigan|minnesota|mississippi|missouri|montana|nebraska|nevada|new hampshire|new jersey|new mexico|north carolina|north dakota|ohio|oklahoma|oregon|pennsylvania|rhode island|south carolina|south dakota|tennessee|texas|utah|vermont|virginia|washington|west virginia|wisconsin|wyoming";
const US_CODES = new Set("AL AK AZ AR CA CO CT DE FL GA HI ID IL IN IA KS KY LA ME MD MA MI MN MS MO MT NE NV NH NJ NM NY NC ND OH OK OR PA RI SC SD TN TX UT VT VA WA WV WI WY DC".split(" "));
/** Names that are both a country and somewhere else (Georgia the US state, Jersey…): never placed on their own. */
const AMBIGUOUS = new Set(["georgia", "jersey", "guinea", "congo", "niger", "dominica", "washington", "cambridge", "valencia", "victoria", "punjab", "kashmir"]);

const norm = (s: string) => s.normalize("NFKD").replace(/[̀-ͯ]/g, "").toLowerCase().replace(/\s+/g, " ").trim();

const NAMES = new Map<string, string>();
for (const [code, name] of Object.entries(COUNTRY_NAMES)) NAMES.set(norm(name), code);
for (const [k, code] of Object.entries(ALIASES)) NAMES.set(norm(k), code);
for (const k of AMBIGUOUS) NAMES.delete(k);
const PLACE = new Map<string, string>();
for (const [k, code] of Object.entries(PLACES)) PLACE.set(norm(k), code);
for (const s of US_STATES.split("|")) if (!AMBIGUOUS.has(s)) PLACE.set(s, "US");
// Longest first: "south korea" before "korea", "new mexico" before "mexico".
const WORDS = [...NAMES.entries(), ...PLACE.entries()].filter(([k]) => k.length >= 4).sort((a, b) => b[0].length - a[0].length);
const escape = (s: string) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const WORD_RES = WORDS.map(([k, code]) => [new RegExp(`(^|[^\\p{L}])${escape(k)}($|[^\\p{L}])`, "u"), code] as const);

/** Towns and regions from GeoNames (lib/places.ts): read once, on first use. Names the tables above already answer, and
 * the ambiguous ones, are left to them. */
let GAZ: Map<string, string> | null = null;
function gazetteer(): Map<string, string> {
  if (GAZ) return GAZ;
  GAZ = new Map();
  for (const line of GAZETTEER.split("\n")) {
    const [code, ...names] = line.split("\t");
    if (!COUNTRY_NAMES[code]) continue;
    for (const k of names) if (!AMBIGUOUS.has(k) && !NAMES.has(k) && !PLACE.has(k)) GAZ.set(k, code);
  }
  return GAZ;
}
/** "75005 Paris", "Paris 75005", "Cergy 95000": a postal code around a town's name. */
const unpostal = (k: string) => k.replace(/^\d{3,6}(-\d{3,4})? /, "").replace(/ \d{3,6}(-\d{3,4})?$/, "").replace(/^[a-z]{1,2}-\d{3,6} /, "");

/** The ISO code of the country a free-text location names, or null. */
export function countryOf(location: string | null | undefined): string | null {
  if (!location) return null;
  const raw = location.slice(0, 200);
  // A flag emoji: two regional indicator symbols.
  const flag = /([\u{1F1E6}-\u{1F1FF}])([\u{1F1E6}-\u{1F1FF}])/u.exec(raw);
  if (flag) {
    const code = String.fromCharCode(flag[1].codePointAt(0)! - 0x1f1e6 + 65, flag[2].codePointAt(0)! - 0x1f1e6 + 65);
    if (COUNTRY_NAMES[code]) return code;
  }
  const parts = raw.split(/[,/|;·•()\[\]]+| - | – | — /).map((p) => p.trim()).filter(Boolean);
  const keys = parts.map(norm);
  // 1. A country name, last part first ("London, Ontario, Canada").
  for (let i = keys.length - 1; i >= 0; i--) { const c = NAMES.get(keys[i]); if (c) return c; }
  // 2. A known city or region.
  for (let i = keys.length - 1; i >= 0; i--) { const c = PLACE.get(keys[i]); if (c) return c; }
  // 3. A two-letter code: a US state after a city ("Austin, TX"), else an ISO code written in capitals ("Lyon, FR").
  for (let i = parts.length - 1; i >= 0; i--) {
    const p = parts[i];
    if (!/^[A-Z]{2}$/.test(p)) continue;
    if (i > 0 && US_CODES.has(p)) return "US";
    if (p === "UK") return "GB";
    if (COUNTRY_NAMES[p]) return p;
  }
  // 3b. A town or region from GeoNames, as a whole part ("Rennes", "Rennes, Bretagne", "75005 Paris"); never inside
  // other text, where a town's name may be an ordinary word.
  for (let i = keys.length - 1; i >= 0; i--) {
    const k = unpostal(keys[i]);
    const c = NAMES.get(k) ?? PLACE.get(k) ?? gazetteer().get(k);
    if (c) return c;
  }
  // 4. A name somewhere inside ("Somewhere in France", "Paris area", "based in the USA").
  if (/(^|[^A-Za-z])(USA|U\.S\.A\.)($|[^A-Za-z])/.test(raw)) return "US";
  if (/(^|[^A-Za-z])UK($|[^A-Za-z])/.test(raw)) return "GB";
  const whole = norm(raw);
  for (const [re, code] of WORD_RES) if (re.test(whole)) return code;
  return null;
}

export const countryName = (code: string | null | undefined) => (code && COUNTRY_NAMES[code]) || "Not stated";
